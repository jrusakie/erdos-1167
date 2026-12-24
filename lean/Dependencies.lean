import Transfer.Main
import Transfer.Literal
import Transfer.Sanity
import Transfer.KnownCases
import Erdos1167
import FirstOrder.Final
import FirstOrder.Controls
import FirstOrder.Textbook

/-!
# What the theorems depend on

Run `lake env lean Dependencies.lean` in the folder `lean` after `lake build`. The list of theorems is `checker/roots.txt`; the other checkers use the same list.

The file follows all constants on which these theorems depend, through types, values, constructors and recursion rules. It does this twice: for the
environment as it is, and after every `autoParam α t` and `optParam α v` has been replaced by `α` (this is unfolding a definition). It prints the kinds of declarations that occur.
Then it checks the form of the constructors of all inductive types that occur, conditions (F0)–(F3) below. The data are used in the paper, Appendix A, for the interpretation of
Lean in set theory.

The command fails (exit code 1) if one of these things is found: an axiom other than `propext`, `Classical.choice`, `Quot.sound`; an unsafe or partial constant; after
the unfolding, a nested or mutual inductive type, an exception to (F0)–(F3), a projection from a type that is recursive or has indices, or `Lean.reduceBool` or `Lean.reduceNat`;
or if one of the controls does not behave as expected.
-/
open Lean Meta

/-- Replace `autoParam α t` and `optParam α v` by `α`. -/
partial def erase (e : Expr) : Expr :=
  e.replace fun e =>
    if e.isAppOf ``autoParam && e.getAppNumArgs ≥ 2 then some (erase (mkAppN e.getAppArgs[0]! (e.getAppArgs.extract 2 e.getAppNumArgs)))
    else if e.isAppOf ``optParam && e.getAppNumArgs ≥ 2 then some (erase (mkAppN e.getAppArgs[0]! (e.getAppArgs.extract 2 e.getAppNumArgs)))
    else none

/-- What occurs in an expression. -/
structure Occ where
  seen : Std.HashSet Expr := {}
  consts : NameSet := {}
  lits : Array Literal := #[]

/-- Collects the constants, the structure names in projections, and the literals. -/
partial def collect (e : Expr) : StateM Occ Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  match e with
  | .const n _ => modify fun s => { s with consts := s.consts.insert n }
  | .app a b => collect a; collect b
  | .lam _ a b _ => collect a; collect b
  | .forallE _ a b _ => collect a; collect b
  | .letE _ a b c _ => collect a; collect b; collect c
  | .mdata _ a => collect a
  | .proj n _ a => modify (fun s => { s with consts := s.consts.insert n }); collect a
  | .lit l => modify fun s => { s with lits := s.lits.push l, consts := s.consts.insert (match l with | .natVal _ => ``Nat | .strVal _ => ``String) }
  | _ => return

def occ (e : Expr) : Occ := (StateT.run (collect e) {} : Id _).2

def lits (e : Expr) : Array Literal := (occ e).lits

partial def depClos (env : Environment) (f : Expr → Expr) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then depClos env f rest seen else
    match env.find? n with
    | none => depClos env f rest seen
    | some c =>
      let ex : List Expr := c.type :: (match c.value? (allowOpaque := true) with | some v => [v] | none => [])
      let rl : List Expr := match c with | .recInfo i => i.rules.map (·.rhs) | _ => []
      let used := (ex ++ rl).flatMap fun e => (occ (f e)).consts.toList
      let extra := match c with
        | .inductInfo i => i.ctors ++ i.all ++ [mkRecName n]
        | .ctorInfo i => [i.induct]
        | .recInfo i => i.all ++ (i.rules.map (·.ctor))
        | .quotInfo _ => [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
        | _ => []
      depClos env f (used ++ extra ++ rest) (seen.insert n)

/-- The axioms that may occur. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Prints the data for `roots`, and returns the reasons to reject. If `simple` is set, nested and mutual inductive types are such reasons. -/
def report (name : String) (f : Expr → Expr) (simple : Bool) (roots : List Name) : MetaM (Array String) := do
  let env ← getEnv
  let s := depClos env f roots {}
  let mut ind := 0; let mut thms := 0; let mut defs := 0; let mut recs := 0; let mut ctors := 0
  let mut nested := #[]; let mut mutu := #[]; let mut ax := #[]; let mut opq := #[]; let mut bad := #[]; let mut quot := #[]
  let mut kl := #[]; let mut largeElimProp := #[]; let mut strs := #[]; let mut big := 0; let mut reflexive := #[]
  for n in s.toList do
    let some c := env.find? n | continue
    let ex : List Expr := c.type :: (match c.value? (allowOpaque := true) with | some v => [v] | none => [])
    for e in ex do
      for l in lits (f e) do
        match l with
        | .strVal t => strs := strs.push (n, t)
        | .natVal v => big := max big v
    match c with
    | .inductInfo i =>
      ind := ind + 1
      if i.numNested > 0 then nested := nested.push n
      if i.all.length > 1 then mutu := mutu.push n
      if i.isUnsafe then bad := bad.push n
      if i.isReflexive then reflexive := reflexive.push n
      let isP ← forallTelescopeReducing i.type fun _ b => return b.isProp
      if isP then
        if let some (.recInfo r) := env.find? (mkRecName n) then
          if r.levelParams.length > i.levelParams.length then largeElimProp := largeElimProp.push n
          if r.k then kl := kl.push n
    | .axiomInfo i => ax := ax.push n; if i.isUnsafe then bad := bad.push n
    | .opaqueInfo i => opq := opq.push n; if i.isUnsafe then bad := bad.push n
    | .thmInfo _ => thms := thms + 1
    | .defnInfo i => defs := defs + 1; if i.safety != .safe then bad := bad.push n
    | .recInfo _ => recs := recs + 1
    | .ctorInfo _ => ctors := ctors + 1
    | .quotInfo _ => quot := quot.push n
  logInfo m!"== {name}\nroots {roots}\nconstants {s.size}: definitions {defs}, theorems {thms}, inductive types {ind}, constructors {ctors}, recursors {recs}\naxioms {ax}\nquotient constants {quot}\nnested inductive types {nested}\nmutual inductive types {mutu}\nopaque constants {opq}\nunsafe or partial {bad}\nreflexive (infinitely branching) inductive types {reflexive.size}: {reflexive}\ninductive predicates with elimination into all sorts {largeElimProp.size}\nof these with the K rule {kl.size}: {kl}\nstring literals {strs.size}: {strs.toList.take 8}\nlargest natural number literal {big}"
  let mut out := #[]
  for a in ax do unless allowedAxioms.contains a do out := out.push s!"{name}: axiom {a}"
  for n in bad do out := out.push s!"{name}: unsafe or partial {n}"
  if simple then for n in nested ++ mutu do out := out.push s!"{name}: nested or mutual inductive type {n}"
  if thms == 0 then out := out.push s!"{name}: no theorem"
  return out

/-- `r` is `I params idx`: `n` is the name of `I`, `arity` the number of its parameters and indices, and `idx` does not mention `I`. -/
def resultOk (n : Name) (levels : List Level) (arity : Nat) (params : Array Expr) (r : Expr) : Bool :=
  let args := r.getAppArgs
  r.getAppFn == .const n levels && args.size == arity && args.extract 0 params.size == params &&
    (args.extract params.size args.size).all fun e => (e.find? (·.isConstOf n)).isNone

/-- The form of the constructors. For every inductive type (after unfolding `autoParam` and `optParam`) this checks:
* (F1) a field whose type mentions the inductive type `I` has the type `∀ ys, I params idx`, where the types of `ys` and the terms `idx` do not mention `I`
  (this is the form of the type as it is written: no reduction is made);
* (F2) no type of a field, and no index of the result, contains a variable for an earlier recursive field;
* (F0) the type of `I` is `∀ params idx, Sort u`, as it is written, and the result of a constructor is `I params idx`, with the universe levels and the parameters
  of the declaration, and `idx` does not mention `I`;
* (F3) if the sort of `I` is `Prop`, or can become `Prop` when the universe levels are instantiated, and `I` eliminates into all sorts, then it has at most one constructor, and each
  of its fields is a proof or is one of the arguments of the result.
It returns the exceptions. -/
def forms (n : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | return #[]
  let hasI (e : Expr) : Bool := e.find? (fun x => x.isConstOf n) |>.isSome
  let isP ← forallTelescopeReducing i.type fun _ b => return !b.sortLevel!.isNeverZero
  let large := match env.find? (mkRecName n) with
    | some (.recInfo r) => decide (r.levelParams.length > i.levelParams.length)
    | _ => false
  let mut out := #[]
  if (← forallTelescope (erase i.type) fun ys b => return ys.size != i.numParams + i.numIndices || !b.isSort) then out := out.push s!"F0 {n}: type {← ppExpr i.type}"
  if isP && large && i.ctors.length > 1 then out := out.push s!"F3 {n}: several constructors"
  for c in i.ctors do
    let some ci := env.find? c | continue
    let res ← forallTelescope (erase ci.type) fun xs r => do
      let mut out := #[]
      let mut recs : Array FVarId := #[]
      let isResult := resultOk n (i.levelParams.map .param) (i.numParams + i.numIndices) (xs.extract 0 i.numParams)
      let mentions (recs : Array FVarId) (e : Expr) : Bool := e.hasAnyFVar recs.contains
      for x in xs.extract i.numParams xs.size do
        let t := erase (← inferType x)
        if mentions recs t then out := out.push s!"F2 {c}: field type {← ppExpr t}"
        if hasI t then
          let ok ← forallTelescope t fun ys b => do
            let dom ← ys.allM fun y => return !(hasI (← inferType y))
            return dom && isResult b
          if !ok then out := out.push s!"F1 {c}: field type {← ppExpr t}"
          recs := recs.push x.fvarId!
      if !isResult r then out := out.push s!"F0 {c}: result {← ppExpr r}"
      if r.getAppArgs.any (mentions recs) then out := out.push s!"F2 {c}: result {← ppExpr r}"
      if isP && large then
        for x in xs.extract i.numParams xs.size do
          unless (← isProof x) || r.getAppArgs.contains x do out := out.push s!"F3 {c}: field {← ppExpr x}"
      return out
    out := out ++ res
  return out

/-- The structure names in the projections in `e`. -/
partial def projs (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (a, b) => (a.insert e, b)
  match e with
  | .app a b | .lam _ a b _ | .forallE _ a b _ => projs a; projs b
  | .letE _ a b c _ => projs a; projs b; projs c
  | .mdata _ a => projs a
  | .proj n _ a => modify (fun (x, y) => (x, y.insert n)); projs a
  | _ => return

/-- Prints the data on the inductive types on which `roots` depend, after the unfolding, and returns the reasons to reject. -/
def reportForms (name : String) (roots : List Name) : MetaM (Array String) := do
  let env ← getEnv
  let s := depClos env erase roots {}
  let mut ind : Nat := 0; let mut out : Array String := #[]; let mut zero : Array Name := #[]; let mut prs : NameSet := {}
  for n in s.toList do
    let some c := env.find? n | continue
    for e in c.type :: (c.value? (allowOpaque := true)).toList do
      prs := (((projs (erase e)).run ({}, prs)).run.2).2
    if let .inductInfo i := c then
      ind := ind + 1
      out := out ++ (← forms n)
      if ← forallTelescopeReducing i.type fun _ b => return !b.isProp && !b.sortLevel!.isNeverZero then zero := zero.push n
  let badProj := prs.toList.filter fun n => match env.find? n with | some (.inductInfo i) => i.numIndices > 0 || i.isRec | _ => true
  let nat := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.mod, ``Nat.div, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight]
  logInfo m!"== further data, {name}\ntypes in a sort that is not Prop but can become Prop: {zero}\nstructures with projections {prs.size}, of these recursive or with indices: {badProj}\narithmetic functions with a special rule: {nat.filter s.contains}\nLean.reduceBool or Lean.reduceNat: {s.contains ``Lean.reduceBool || s.contains ``Lean.reduceNat}"
  logInfo m!"== form of the constructors, {name}\ninductive types checked {ind}\nexceptions to (F0), (F1), (F2), (F3): {out.size} {out}"
  let mut rej := out.map fun e => s!"{name}: {e}"
  for n in badProj do rej := rej.push s!"{name}: projection from {n}"
  if s.contains ``Lean.reduceBool || s.contains ``Lean.reduceNat then rej := rej.push s!"{name}: Lean.reduceBool or Lean.reduceNat"
  if ind == 0 then rej := rej.push s!"{name}: no inductive type"
  return rej

/-- Controls: types that are not of the simple form must be reported. -/
inductive ControlNested | mk (l : List ControlNested)
abbrev Telescope (A : Nat → Type) := ∀ n : Nat, A (Nat.succ n)
inductive ControlHidden : Nat → Type | mk : Telescope ControlHidden → ControlHidden 0
abbrev NatFamily := Nat → Type
inductive ControlType : NatFamily | mk : ControlType 0
inductive ControlLater | leaf | mk (x : ControlLater) (h : Function.const ControlLater Nat x)

run_meta do
  let a ← forms ``ControlNested
  let b ← forms ``ControlLater
  let h ← forms ``ControlHidden
  let t ← forms ``ControlType
  logInfo m!"== controls (exceptions are expected here)\n{a}\n{b}\n{h}\n{t}"
  if a.isEmpty || b.isEmpty || h.isEmpty || t.isEmpty then throwError "the control failed"

/- Controls for (F0). A type that violates it cannot be declared (the next command must fail), so `resultOk` is tested on
expressions: `List` is treated as a family with one index and no parameter. -/
/-- error: (kernel) invalid return type for 'ControlIndex.mk' -/
#guard_msgs in
inductive ControlIndex : Type → Type | mk : ControlIndex (ControlIndex Empty)

run_meta do
  let l (e : Expr) : Expr := .app (.const ``List [.zero]) e
  let nat : Expr := .const ``Nat []
  let good := resultOk ``List [.zero] 1 #[] (l nat)
  let bad := #[resultOk ``List [.zero] 1 #[] (l (l nat)), resultOk ``List [.succ .zero] 1 #[] (l nat), resultOk ``List [.zero] 1 #[.const ``Bool []] (l nat),
    resultOk ``List [.zero] 1 #[] (.const ``List [.zero])]
  logInfo m!"== controls for (F0): accepted {good}, accepted although wrong {bad}"
  if !good || bad.any id then throwError "the control for (F0) failed"

/- Control for the axioms: a proof of `False` from `sorryAx` is added to a copy of the environment, and `report` must reject it. -/
run_meta do
  let r ← withoutModifyingState do
    let proof := mkApp2 (.const ``sorryAx [.zero]) (.const ``False []) (.const ``Bool.false [])
    addDecl (.thmDecl { name := `ControlAxiom, levelParams := [], type := .const ``False [], value := proof })
    report "control" id false [`ControlAxiom]
  logInfo m!"== control for the axioms (a rejection is expected here)\n{r}"
  if r.isEmpty then throwError "the control for the axioms failed"

run_meta do
  let mut roots : List Name := []
  for line in (← IO.FS.readFile "../checker/roots.txt").splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let some (.thmInfo _) := (← getEnv).find? line.toName | throwError "{line} is not a theorem of the project"
    roots := line.toName :: roots
  roots := roots.reverse
  if roots.length < 50 then throwError "checker/roots.txt has only {roots.length} names"
  let mut rej := #[]
  rej := rej ++ (← report "the theorems in checker/roots.txt, as compiled" id false roots)
  rej := rej ++ (← report "the theorems in checker/roots.txt, autoParam and optParam unfolded" erase true roots)
  rej := rej ++ (← reportForms "the theorems in checker/roots.txt" roots)
  unless rej.isEmpty do throwError "rejected: {rej}"
  logInfo m!"== result: nothing was rejected"
