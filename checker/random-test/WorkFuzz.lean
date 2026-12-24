import Lean4Lean.Replay
import WorkDecls
open Lean Lean4Lean

abbrev LMap := List (Name × Nat)
def evalL (ρ : LMap) : Level → Nat
  | .zero => 0 | .succ l => evalL ρ l + 1
  | .max a b => Nat.max (evalL ρ a) (evalL ρ b)
  | .imax a b => let v := evalL ρ b; if v = 0 then 0 else Nat.max (evalL ρ a) v
  | .param n => (ρ.lookup n).getD 0 | .mvar _ => 0

structure St where
  fuel : Nat := 20000
  assumed : Bool := false

/-- Values. `set`, `fn`, `pit`, `tup`, `univ`, `ind` are canonical after `force`; `lam`, `pi` are lazy. -/
unsafe inductive V where
  | set (xs : Array V)
  | tup (k : Nat) (xs : Array V)
  | fn (t : Array (V × V))          -- nonempty table with nonempty values, finite domain
  | pit (t : Array (V × V))         -- product, finite domain, some infinite factor, no empty factor
  | univ (n : Nat)                  -- n ≥ 1
  | ind (I : Name) (ls : List Nat) (ps is : Array V) (lvl : Nat) (m : V → St → Except String (Bool × St))
  | lam (A : V) (f : V → St → Except String (V × St))
  | pi (A : V) (B : V → St → Except String (V × St))

abbrev EM := StateT St (Except String)
def unk {α} (s : String) : EM α := throw s
def tick : EM Unit := do
  let s ← get
  if s.fuel = 0 then throw "fuel"
  set { s with fuel := s.fuel - 1 }

namespace V
unsafe def empty : V := .set #[]
unsafe def one : V := .set #[.set #[]]
unsafe def tag : V → Nat | .set _ => 0 | .tup .. => 1 | .fn _ => 2 | .pit _ => 3 | .univ _ => 4 | .ind .. => 5 | .lam .. => 6 | .pi .. => 7

unsafe instance : Inhabited V := ⟨empty⟩

mutual
unsafe def cmp (a b : V) : EM Ordering := do
  match a, b with
  | .set x, .set y => cmpA x y
  | .tup k x, .tup l y => if k != l then return compare k l else cmpA x y
  | .fn x, .fn y | .pit x, .pit y => cmpT x y
  | .univ n, .univ m => return compare n m
  | .ind I ls ps is _ _, .ind J ls' ps' is' _ _ =>
    if I != J then return I.cmp J
    if ls != ls' then return compare (toString ls) (toString ls')
    return (← cmpA ps ps').then (← cmpA is is')
  | .lam .., _ | .pi .., _ | _, .lam .. | _, .pi .. => unk "cmp lazy"
  | _, _ => return compare a.tag b.tag
unsafe def cmpA (x y : Array V) : EM Ordering := do
  if x.size != y.size then return compare x.size y.size
  for i in [0:x.size] do
    let c ← cmp x[i]! y[i]!
    if c != .eq then return c
  return .eq
unsafe def cmpT (x y : Array (V × V)) : EM Ordering := do
  if x.size != y.size then return compare x.size y.size
  for i in [0:x.size] do
    let c ← cmp x[i]!.1 y[i]!.1
    if c != .eq then return c
    let c ← cmp x[i]!.2 y[i]!.2
    if c != .eq then return c
  return .eq
end
unsafe def insertBy (key : α → V) (a : α) (xs : Array α) : EM (Array α) := do
  let mut out := #[]; let mut done := false
  for x in xs do
    if done then out := out.push x else
    match ← cmp (key a) (key x) with
    | .lt => out := (out.push a).push x; done := true
    | .eq => out := out.push x; done := true
    | .gt => out := out.push x
  return if done then out else out.push a

unsafe def isInfinite : V → Bool | .univ _ | .ind .. | .pit _ => true | _ => false

mutual
/-- canonical form; throws if the value cannot be put in canonical form -/
unsafe def force (a : V) : EM V := do
  tick
  match a with
  | .set xs =>
    let mut out := #[]
    for x in xs do out ← insertBy id (← force x) out
    return .set out
  | .tup k xs => return .tup k (← xs.mapM force)
  | .ind I ls ps is l m => return .ind I ls (← ps.mapM force) (← is.mapM force) l m
  | .fn _ | .pit _ | .univ _ => return a
  | .lam A f =>
    let t ← table A f true
    return if t.isEmpty then empty else .fn t
  | .pi A B =>
    let t ← table A B false
    if t.any (fun (_, v) => v matches .set #[]) then return empty
    if t.any (·.2.isInfinite) then return .pit t
    let mut fs : Array (Array (V × V)) := #[#[]]
    for (a, B) in t do
      let .set ys := B | unk "pi factor"
      let mut gs := #[]
      for f in fs do for y in ys do
        gs := gs.push (if y matches .set #[] then f else f.push (a, y))
      fs := gs
      if fs.size > 300 then unk "pi too large"
    let mut out := #[]
    for f in fs do out ← insertBy id (if f.isEmpty then empty else .fn f) out
    return .set out
unsafe def table (A : V) (f : V → EM V) (dropEmpty : Bool) : EM (Array (V × V)) := do
  let .set xs ← force A | unk "infinite domain"
  let mut t := #[]
  for x in xs do
    let y ← force (← f x)
    if !(dropEmpty && (y matches .set #[])) then t := t.push (x, y)
  return t
end

unsafe def natMem (x : V) : EM Bool := do
  match ← force x with
  | .tup 1 #[] => return true
  | .tup 2 #[y] => natMem y
  | _ => return false
unsafe def nat : V := .ind ``Nat [] #[] #[] 1 natMem

/-- some elements of an infinite set -/
unsafe def samples (A : V) : EM (Array V) := do
  match A with
  | .univ n =>
    let b := V.set #[.tup 1 #[], .tup 2 #[]]
    return #[empty, one, b, nat] ++ (if n ≥ 2 then #[.univ 1] else #[])
  | .ind ``Nat .. => return #[.tup 1 #[], .tup 2 #[.tup 1 #[]], .tup 2 #[.tup 2 #[.tup 1 #[]]]]
  | _ => return #[]

mutual
unsafe def eq (a b : V) : EM Bool := do
  let quick : EM Bool := do
    return (← cmp (← force a) (← force b)) == .eq
  match a, b with
  | .lam A f, .lam B g =>
    try quick catch _ =>
      let S ← (do match ← force A with | .set xs => pure xs | A => samples A)
      let S' ← (do match ← force B with | .set xs => pure xs | B => samples B)
      for s in S ++ S' do
        if !(← eq (← app a s) (← app b s)) then return false
      modify ({ · with assumed := true })
      return true
  | .lam A _, o | o, .lam A _ =>
    try quick catch e =>
      match o with
      | .univ _ | .ind .. | .tup .. | .pit _ => 
        return false
      | _ => 
       let S ← (do match ← force A with | .set xs => pure xs | A => samples A)
       for s in S do
        if !(← eq (← app a s) (← app b s)) then return false
       throw e
  | .pi A B, .pi A' B' =>
    try quick catch _ =>
      if !(← eq A A') then unk "pi"
      for s in ← samples (← force A) do
        if !(← eq (← B s) (← B' s)) then unk "pi"
      modify ({ · with assumed := true })
      return true
  | _, _ => quick

unsafe def app (F a : V) : EM V := do
  tick
  match F with
  | .lam A f => if ← mem a A then f a else return empty
  | .fn t =>
    for (k, v) in t do if ← eq k a then return v
    return empty
  | _ => return empty

unsafe def rank (a : V) : EM Nat := do
  match a with
  | .set #[] | .set #[.set #[]] => return 0
  | .set xs | .tup _ xs => return (← xs.mapM rank).foldl Nat.max 1
  | .fn t | .pit t => return (← t.mapM fun (a, b) => do return Nat.max (← rank a) (← rank b)).foldl Nat.max 1
  | .univ n => return n + 1
  | .ind _ _ _ _ l _ => return l
  | .lam A f | .pi A f =>
    try rank (← force a) catch _ =>
      let S ← (do match ← force A with | .set xs => pure xs | A => samples A)
      let r ← S.mapM fun s => do rank (← f s)
      modify ({ · with assumed := true })
      -- a proposition stays a proposition
      if a matches .pi .. then if r.all (· == 0) then return 0
      return r.foldl Nat.max (Nat.max 1 (← rank A))

unsafe def mem (x S : V) : EM Bool := do
  tick
  match S with
  | .set xs => for y in xs do { if ← eq x y then return true }; return false
  | .univ n => return (← rank x) ≤ n
  | .pi A B =>
    let .set as ← force A |
      match x with
      | .set #[] | .lam .. =>
        if let .lam A' _ := x then
          if !(← eq A A') then return false
        for a in ← samples (← force A) do
          if !(← mem (← app x a) (← B a)) then return false
        modify ({ · with assumed := true })
        return true
      | _ => return false
    match x with
    | .set #[] => pure ()
    | .fn t => for (k, _) in t do { if !(← mem k (.set as)) then return false }
    | .lam A' f =>
      match ← force A' with
      | .set bs => for b in bs do { if !(← mem b (.set as)) then if !(← eq (← f b) empty) then return false }
      | _ => return false
    | _ => return false
    for a in as do if !(← mem (← app x a) (← B a)) then return false
    return true
  | .pit t =>
    match x with
    | .set #[] | .fn _ | .lam .. => pure ()
    | _ => return false
    let B (a : V) : EM V := do
      for (k, v) in t do if ← eq k a then return v
      return empty
    mem x (.pi (.set (t.map (·.1))) B)
  | .ind _ _ _ _ _ m => m x
  | _ => return false
end
end V

structure Cx where
  env : Kernel.Environment
  lv : LMap := []
  fv : FVarId → Option Expr := fun _ => none   -- unused
  depth : Nat := 6                              -- depth of derivations for recursive propositions

abbrev Rho := List (FVarId × NonScalar)

namespace V
unsafe def toNS (v : V) : NonScalar := unsafeCast v
unsafe def ofNS (v : NonScalar) : V := unsafeCast v

unsafe def natV : Nat → V | 0 => .tup 1 #[] | n+1 => .tup 2 #[natV n]

def resultSort : Expr → Level
  | .forallE _ _ b _ => resultSort b
  | .sort l => l
  | _ => .zero
def resultArgs (np : Nat) : Expr → Array Expr
  | .forallE _ _ b _ => resultArgs np b
  | e => e.getAppArgs[np:]
def isRecField (I : Name) : Expr → Bool
  | .forallE _ _ b _ => isRecField I b
  | e => e.getAppFn.isConstOf I

/-- `n` iterated `lam`s over the telescope `ty`; `k` gets the arguments. -/
unsafe def tele (ev : Expr → List V → EM V) : Nat → Expr → List V → Array V → (Array V → EM V) → EM V
  | 0, _, _, acc, k => k acc
  | n+1, .forallE _ d b _, bs, acc, k => do
    let A ← ev d bs
    return .lam A fun a => tele ev n b (a :: bs) (acc.push a) k
  | _, _, _, _, _ => unk "telescope"

mutual
unsafe def eval (cx : Cx) (ρ : Rho) (e : Expr) (bs : List V) : EM V := do
  tick
  match e with
  | .bvar i => match bs[i]? with | some v => return v | none => unk "bvar"
  | .fvar x => match ρ.lookup x with | some v => return ofNS v | none => unk "fvar"
  | .mvar _ => unk "mvar"
  | .sort l => match evalL cx.lv l with | 0 => return .set #[empty, one] | n+1 => return .univ (n+1)
  | .const c ls => evalC cx c (ls.map (evalL cx.lv))
  | .app f a => app (← eval cx ρ f bs) (← eval cx ρ a bs)
  | .lam _ d b _ => return .lam (← eval cx ρ d bs) fun a => eval cx ρ b (a :: bs)
  | .forallE _ d b _ => return .pi (← eval cx ρ d bs) fun a => eval cx ρ b (a :: bs)
  | .letE _ _ v b _ => eval cx ρ b ((← eval cx ρ v bs) :: bs)
  | .lit (.natVal n) => return natV n
  | .lit (.strVal s) => eval cx ρ (.strLitToConstructor s) bs
  | .mdata _ e => eval cx ρ e bs
  | .proj _ i s =>
    match ← eval cx ρ s bs with
    | .tup _ xs => return xs[i]?.getD empty
    | _ => return empty

unsafe def evalC (cx : Cx) (c : Name) (ls : List Nat) : EM V := do
  let some ci := cx.env.find? c | unk "const"
  let cx' : Cx := { cx with lv := ci.levelParams.zip ls }
  let ev (e : Expr) (bs : List V) := eval cx' [] e bs
  match ci with
  | .defnInfo i => ev i.value []
  | .thmInfo i => ev i.value []
  | .opaqueInfo i => ev i.value []
  | .axiomInfo _ => if c == ``Classical.choice then unk "choice" else return empty
  | .quotInfo _ =>
    let n := ls.headD 0
    match c with
    | ``Quot => tele ev 2 ci.type [] #[] fun as => do
        if n = 0 then return as[0]!
        let .set xs ← force as[0]! | unk "quot of an infinite type"
        let mut out := #[]
        for x in xs do out ← insertBy id (← cls as[1]! xs x) out
        return .set out
    | ``Quot.mk => tele ev 3 ci.type [] #[] fun as => do
        if n = 0 then return as[2]!
        let .set xs ← force as[0]! | unk "quot of an infinite type"
        cls as[1]! xs as[2]!
    | ``Quot.lift => tele ev 6 ci.type [] #[] fun as => do
        if n = 0 then app as[3]! as[5]! else
        let .set xs ← force as[5]! | unk "class"
        app as[3]! xs[0]!
    | _ => return empty
  | .inductInfo i => (tele ev (i.numParams + i.numIndices) i.type [] #[] (fun as =>
      indVal cx i ls (as.extract 0 i.numParams) (as.extract i.numParams as.size)))
  | .ctorInfo i =>
    let some (.inductInfo I) := cx.env.find? i.induct | unk "ind"
    let l := evalL cx'.lv (resultSort I.type)
    tele ev (i.numParams + i.numFields) i.type [] #[] fun as =>
      return if l = 0 then empty else .tup (i.cidx + 1) (as.extract i.numParams as.size)
  | .recInfo i =>
    let some (.inductInfo I) := cx.env.find? i.all.head! | unk "ind"
    let large := i.levelParams.length > I.levelParams.length
    let v := if large then ls.headD 0 else 0
    let l := evalL (I.levelParams.zip (if large then ls.tail else ls)) (resultSort I.type)
    let nf := i.numParams + i.numMotives + i.numMinors
    tele ev (nf + i.numIndices + 1) i.type [] #[] fun as => do
      let go (rule : RecursorRule) (fields : Array V) : EM V := do
        let mut r ← ev rule.rhs []
        for a in (as.extract 0 nf) ++ fields do r ← app r a
        return r
      if l > 0 then
        let .tup k fs ← force as[nf + i.numIndices]! | unk "major"
        let some rule := i.rules[k-1]? | unk "rule"
        go rule fs
      else if v = 0 then return empty
      else
        let [rule] := i.rules | unk "large elimination"
        let some (.ctorInfo ct) := cx.env.find? rule.ctor | unk "ctor"
        let ra := resultArgs i.numParams ct.type
        let mut fs := #[]
        for j in [0:ct.numFields] do
          let b := Expr.bvar (ct.numFields - 1 - j)
          match ra.findIdx? (· == b) with
          | some k => fs := fs.push as[nf + k]!
          | none => fs := fs.push empty
        go rule fs

unsafe def cls (r : V) (xs : Array V) (x : V) : EM V := do
  let mut c := #[x]
  for _ in xs do
    for y in xs do
      for z in c do
        if (← eq (← app (← app r y) z) one) || (← eq (← app (← app r z) y) one) then
          c ← insertBy id y c
  force (.set c)

/-- value of `I ps is` -/
unsafe def indVal (cx : Cx) (i : InductiveVal) (ls : List Nat) (ps is : Array V) : EM V := do
  let lv := i.levelParams.zip ls
  let l := evalL lv (resultSort i.type)
  if i.name == ``Nat then return nat
  if l = 0 then
    if i.isRec && cx.depth = 0 then return empty
    let cx := { cx with lv, depth := if i.isRec then cx.depth - 1 else cx.depth }
    let mut unknown := false
    for c in i.ctors do
      let some (.ctorInfo ct) := cx.env.find? c | unk "ctor"
      let ty := (List.range i.numParams).foldl (fun t _ => t.bindingBody!) ct.type
      try
        if ← search cx i.numParams ct.numFields is (resultArgs i.numParams ct.type) ty ps.toList.reverse then return one
      catch e => if e == "fuel" then throw e else unknown := true
    if unknown then unk "inductive proposition"
    return empty
  else
    let cx := { cx with lv }
    let m (x : V) : EM Bool := do
      let .tup k fs ← force x | return false
      let some c := i.ctors[k-1]? | return false
      let some (.ctorInfo ct) := cx.env.find? c | unk "ctor"
      if fs.size != ct.numFields then return false
      let mut ty := ct.type
      let mut bs : List V := []
      for p in ps do ty := ty.bindingBody!; bs := p :: bs
      for f in fs do
        if !(← mem f (← eval cx [] ty.bindingDomain! bs)) then return false
        ty := ty.bindingBody!; bs := f :: bs
      let ra := ty.getAppArgs[i.numParams:].toArray
      for h : j in [0:ra.size] do
        if !(← eq (← eval cx [] ra[j] bs) is[j]!) then return false
      return true
    if i.isRec then return .ind i.name ls ps is l m
    let mut out := #[]
    let mut k := 0
    for c in i.ctors do
      k := k + 1
      let some (.ctorInfo ct) := cx.env.find? c | unk "ctor"
      let ty := (List.range i.numParams).foldl (fun t _ => t.bindingBody!) ct.type
      match ← enum cx i.numParams is ct.numFields ty ps.toList.reverse #[] with
      | none => return .ind i.name ls ps is l m
      | some fss => for fs in fss do out ← insertBy id (← force (.tup k fs)) out
    return .set out

unsafe def enum (cx : Cx) (np : Nat) (is : Array V) (n : Nat) (ty : Expr) (bs : List V) (acc : Array V) : EM (Option (Array (Array V))) := do
  match n with
  | 0 =>
    let ra := ty.getAppArgs[np:].toArray
    for h : j in [0:ra.size] do
      if !(← eq (← eval cx [] ra[j] bs) is[j]!) then return some #[]
    return some #[acc]
  | n+1 =>
    let A ← try force (← eval cx [] ty.bindingDomain! bs) catch e => if e == "fuel" then throw e else return none
    let .set xs := A | return none
    let mut out := #[]
    for x in xs do
      let some r ← enum cx np is n ty.bindingBody! (x :: bs) (acc.push x) | return none
      out := out ++ r
      if out.size > 64 then return none
    return some out

/-- is there a proof? -/
unsafe def search (cx : Cx) (np nf : Nat) (is : Array V) (ra : Array Expr) (ty : Expr) (bs : List V) : EM Bool := do
  match nf with
  | 0 =>
    let ra := ty.getAppArgs[np:].toArray
    for h : j in [0:ra.size] do
      if !(← eq (← eval cx [] ra[j] bs) is[j]!) then return false
    return true
  | n+1 =>
    let A ← eval cx [] ty.bindingDomain! bs
    match ra.findIdx? (· == .bvar n) with
    | some k => if ← mem is[k]! A then search cx np n is ra ty.bindingBody! (is[k]! :: bs) else return false
    | none =>
      let (xs, total) ← (do match ← force A with | .set xs => pure (xs, true) | A => pure (← samples A, false))
      for x in xs do if ← search cx np n is ra ty.bindingBody! (x :: bs) then return true
      if total then return false else unk "search"
end
end V

open Lean4Lean.Primitive in
def atoms : Array Expr :=
  let u := Level.param `u
  let c n ls := mkConst n ls
  #[ q(Bool), q(True), q(False), q(Empty), q(Unit), q(Prop), q(Type), q(Nat), q(Nonempty Bool), q(W.DP), q(W.D), q(W.Ex2), q(W.Al), q(W.AlP),
  q(Bool × Bool), q(Bool × Unit), q(∃ x : Bool, x = true), q(True ∧ True),
  q(true), q(false), q(True.intro), q(()), q(@False.elim), q(@False.rec), q(@Empty.rec), .lit (.natVal 0), .lit (.natVal 2), q(Nat.succ), q(Nat.zero), q(Nat.add), q(Nat.sub), q(Nat.beq), q(Nat.pred), q(@Nat.rec (fun _ => Bool)), q(@Nat.rec (fun _ => Nat)), q(@Nat.rec (fun _ => Type) Bool), q(@Nat.rec), mkConst ``W.P.rec [.param `u], mkConst ``W.R.rec [.param `u], mkConst ``Eq.rec [.param `u, .one], q(W.tt), q(W.op),
  q(@Eq Bool), q(@Eq.refl Bool), q(@Eq Prop), q(@Eq.refl Unit), q(@Prod.mk Bool Bool), q(@Prod.mk Bool Unit), q(@And.intro), q(And),
  q(@Exists.intro Bool), q(@Exists Bool), q(@Nonempty.intro Bool), q(@Nonempty.intro), q(Nonempty),
  q(fun x : Bool => x), q(fun x : Bool => true), q(fun x : Bool => x = true), q(fun _ : Bool => Bool), q(fun _ : Bool => Unit), q(fun _ : Bool => True),
  q(@Bool.rec (fun _ => Bool)), q(@Bool.rec (fun _ => Prop)), q(@Bool.rec (fun _ => Unit)), q(@Bool.rec (fun _ => Type) Bool Unit), q(@Bool.rec (fun _ => Type) Empty Unit),
  mkConst ``Bool.rec [.zero], mkConst ``Bool.rec [.one],
  mkConst ``Eq.rec [.one, .one], mkApp (mkConst ``Eq.rec [.one, .one]) q(Bool), mkApp (mkConst ``Eq.rec [.succ .one, .one]) q(Bool), mkApp (mkConst ``Eq.rec [.zero, .one]) q(Bool),
  mkApp (mkConst ``Eq.rec [.one, .succ .zero]) q(Unit), mkApp (mkConst ``Eq.rec [.one, .one]) q(Prop),
  mkConst ``W.P [], mkConst ``W.P.mk [], mkConst ``W.P.rec [.one], mkConst ``W.P.rec [.zero], mkConst ``W.P.rec [.succ .one],
  mkConst ``W.R [], mkConst ``W.R.mk [], mkConst ``W.R.rec [.one], q(fun a b : Bool => a = true ∧ b = false), q(fun _ _ : Bool => False), q(fun _ _ : Bool => True),
  c `W.M [u], c `W.M.mk [u], c `W.M.rec [u], c `W.U [u], c `W.U.mk [u], c `W.U.rec [.one, u], c ``PUnit [u], c ``PUnit.unit [u], c ``PUnit.rec [.one, u], c ``PUnit.rec [.zero, u],
  c ``PUnit [.zero], c ``PUnit.unit [.zero], c ``PUnit.rec [.one, .zero], c ``PEmpty [u], c ``PEmpty.rec [.one, u],
  q(W.T), q(@W.T.mk), q(@W.T.rec), q(W.TP), q(@W.TP.mk), q(@W.TP.rec), q(W.S1), q(@W.S1.mk), q(@W.S1.rec), q(@W.S1.h), q(W.D.mk), q(@W.D.rec), q(@W.D.rec (fun _ => Bool)), q(W.D.b), q(W.D.h), q(W.DP.mk), q(@W.DP.rec),
  q(W.V), q(W.V.t), q(W.V.f), q(@W.V.rec), q(@W.V.rec (fun _ _ => Bool)), q(W.K), q(@W.K.mk), q(@W.K.rec), q(W.Ex2.mk), q(@W.Ex2.rec),
  q(W.idB), q(W.not'), q(W.constT), q(W.uu), q(@Quot Bool), q(@Quot.mk Bool), q(@Quot.lift Bool), q(@Quot.ind Bool), q(@Quot.sound Bool), q(@Quot True), q(@Quot.mk True), q(@Quot.lift True), q(@propext),
  mkApp (mkConst ``Quot [u]) (mkConst ``PUnit [u]), mkApp (mkConst ``Quot.mk [u]) (mkConst ``PUnit [u]), mkApp (mkConst ``Quot.lift [u, .one]) (mkConst ``PUnit [u]),
  q(@Subtype Bool), q(@Subtype.mk Bool), q(@Subtype.val Bool), q(@Prod.fst Bool Bool), q(@Prod.snd Bool Unit), q(@Prod.rec Bool Bool), q(Decidable), q(@Decidable.isTrue), q(@Decidable.decide), q(@id Bool), mkConst ``id [u], mkConst ``rfl [u], q(Not), q(Bool → Bool), q(Bool → Unit), q(Empty → Bool), q(False → Bool), q(Bool → True), q(Unit → Bool) ]

open Lean4Lean.Primitive in
def recs : Array Expr :=
  let u := Level.param `u
  #[ q(@W.P.rec true (fun _ _ => Bool) (fun y _ => y)), q(@W.P.rec false (fun _ _ => Bool)), q(@W.P.rec true (fun _ _ => Bool) (fun y _ => W.not' y) true), q(@W.P.rec true (fun _ _ => Unit)),
     q(@W.R.rec (fun a b : Bool => a = true ∧ b = false) (fun _ _ => Bool) (fun x _ _ => x)), q(@W.R.rec (fun a b : Bool => a = true ∧ b = false) (fun _ _ => Bool) (fun x _ _ => W.not' x) false), q(@W.R.rec (fun _ _ : Bool => False) (fun _ _ => Bool)),
     q(@W.R.rec (fun _ _ : Bool => False) (fun x _ => (y : Bool) → False → Bool) (fun _ _ ih y h => ih y h y h)),
     q(@Eq.rec Bool true (fun _ _ => Bool)), q(@Eq.rec Bool true (fun _ _ => Bool) false), q(@Eq.rec Bool true (fun x _ => W.V x) W.V.t), q(@Eq.rec Unit () (fun _ _ => Bool)), q(@Eq.rec Prop True (fun p _ => p → Bool)),
     q(@Quot.lift Bool (fun _ _ => True) Unit W.uu (fun _ _ _ => rfl)), q(@Quot.lift Bool (fun a b => a = b) Bool W.not' (fun _ _ h => h ▸ rfl)), q(@Quot.lift Bool (fun _ _ => True) Bool W.constT (fun _ _ _ => rfl)), q(@Quot.lift True (fun _ _ => True) Bool (fun _ => true) (fun _ _ _ => rfl)),
     q(@Quot.ind Bool (fun _ _ => True) (fun _ => True) (fun _ => True.intro)),
     q(@W.K.rec true (fun _ _ => Bool)), q(@W.K.rec true (fun _ _ => Bool) false true), q(@W.V.rec (fun _ _ => Bool) true (fun b _ => b)), q(@W.V.rec (fun _ _ => Bool) false (fun b _ => W.not' b)), q(@W.S1.rec True (fun _ => Bool)), q(@W.S1.rec (true = true) (fun _ => Bool)), q(@W.D.rec (fun _ => Bool) (fun b _ => b)), q(@W.D.rec (fun _ => Bool) (fun b _ => W.not' b)),
     q(@W.DP.rec (fun _ => Bool)), q(@W.DP.rec (fun _ => Bool) (fun _ _ => true)), q(@And.rec True True (fun _ => Bool) (fun _ _ => true)), q(@W.TP.rec True (fun _ => Bool)), q(@W.TP.rec (true = true) (fun _ => Unit)), q(@W.T.rec true (fun _ => Bool)), q(@W.T.rec true (fun _ => Bool) false),
     mkApp (mkConst ``PUnit.rec [.one, u]) (.lam `x (mkConst ``PUnit [u]) q(Bool) .default), mkApp (mkConst `W.U.rec [.one, u]) (.lam `x (mkConst `W.U [u]) q(Bool) .default), mkApp (mkConst `W.U.rec [.zero, u]) (.lam `x (mkConst `W.U [u]) q(True) .default),
     q(@W.Ex2.rec (fun _ => True)), q(@Nonempty.rec Bool (fun _ => True)), q(@Exists.rec Bool (fun x => x = true) (fun _ => True)), q(@Prod.rec Bool Bool (fun _ => Bool) (fun a b => a)), q(@Prod.rec Bool Bool (fun _ => Bool) (fun a b => W.not' b)), q(@Nat.rec (fun _ => Bool) true (fun _ b => W.not' b)), q(@Nat.rec (fun _ => Bool)),
     q(@Subtype.rec Bool (fun x => x = true) (fun _ => Bool) (fun x _ => x)), q(@Decidable.rec True (fun _ => Bool)), q(@False.rec (fun _ => Bool)), q(@Empty.rec (fun _ => Bool)) ]
open Lean4Lean.Primitive in
def majors : Array Expr :=
  let u := Level.param `u
  #[ q(@W.P.mk true true rfl), q(@W.P.mk true), q(@W.P.mk false false rfl), q(@W.R.mk (fun a b : Bool => a = true ∧ b = false)), q(@W.R.mk (fun _ _ => False)), q(@W.R.mk (fun _ _ => False) true (fun _ h => h.elim)), q(@W.R.mk (fun _ _ => False) false (fun _ h => h.elim)), q(W.R.mk true no1), q(W.R.mk false no2), q(no1), q(no2),
     q(@rfl Bool true), q(@rfl Bool false), q(@rfl Prop True), q(@rfl Unit ()), q(@Quot.mk Bool (fun _ _ => True) true), q(@Quot.mk Bool (fun _ _ => True) false), q(@Quot.mk Bool (fun a b => a = b) true), q(@Quot.mk Bool (fun a b => a = b) false), q(@Quot.mk True (fun _ _ => True) True.intro),
     q(@W.K.mk true), q(W.V.f false rfl), q(@W.S1.mk True True.intro), q(@W.S1.mk (true = true) rfl), q(W.D.mk true rfl), q(W.DP.mk True.intro rfl), q(And.intro True.intro True.intro), q(@W.TP.mk True), q(@W.TP.mk (true = true)), q(@W.T.mk true), q(@W.T.mk false),
     mkConst `W.U.mk [u], q(W.Ex2.mk true rfl), q(W.Ex2.mk false rfl), q((⟨true, rfl⟩ : {x : Bool // x = true})), q(isTrue True.intro), q((true, false)), q((false, true)), q(Nat.succ (Nat.succ 0)), q(W.P), q(@W.P true), q(W.R), q(@Quot Bool (fun _ _ => True)), q(@Quot Bool (fun a b => a = b)) ]

open Lean4Lean.Primitive in
def ctx : List (Name × Expr × Option Expr) :=
  let f n := Expr.fvar ⟨n⟩
  [ (`b, q(Bool), none), (`c, q(Bool), none), (`w, q(False), none), (`e, q(Empty), none), (`p, q(Prop), none), (`hp, f `p, none), (`hp', f `p, none),
    (`f, q(Bool → Bool), none), (`g, q(Bool → Unit), none), (`h, q(Unit → Bool), none), (`s, q(Unit), none), (`d, q(W.D), none), (`pr, q(Bool × Bool), none), (`pu, q(Bool × Unit), none),
    (`n, q(Nonempty Bool), none), (`ln, q(Nonempty Bool), some q(Nonempty.intro true)), (`lnu, q(Nonempty True), some (mkAppN (mkConst ``Nonempty.intro [.one]) #[q(Nat), q(5)])), (`x, q(∃ x : Bool, x = true), none),
    (`lb, q(Bool), some q(true)), (`lt, q(Type), some q(Bool)), (`lv, q(Bool), some (f `b)), (`eb, mkApp3 q(@Eq.{1}) q(Bool) (f `b) q(true), none), (`ec, mkApp3 q(@Eq.{1}) q(Bool) (f `b) (f `c), none),
    (`m, q(Nat), none), (`m2, q(Nat), some (.app q(Nat.succ) (f `m))), (`k, mkApp q(W.V) (f `b), none), (`kt, q(W.V true), none), (`k2, q(W.K true true), none), (`pp, mkApp2 q(W.P) (f `b) (f `c), none), (`rr, mkApp2 q(W.R) q(fun a b : Bool => a = true ∧ b = false) (f `c), none),
    (`q, q(Quot fun a b : Bool => True), none), (`q2, q(Quot fun a b : Bool => a = b), none), (`t1, q(W.T true), none), (`t2, q(W.T false), none), (`dp, q(W.DP), none),
    (`pu1, mkConst ``PUnit [.param `u], none), (`pu2, mkConst ``PUnit [.param `u], none), (`mm, mkApp (mkConst `W.M [.param `u]) (f `pu1), none), (`ffe, q(False → Bool), none), (`fee, q(Empty → Bool), none),
    (`lw, q(True), some (mkApp q(@False.elim True) (f `w))), (`sb, q({x : Bool // x = true}), none), (`eu, mkApp3 q(@Eq.{1}) q(Unit) (f `s) q(()), none), (`a1, q(True ∧ True), none) ]

def lctx0 : LocalContext := ctx.foldl (init := {}) fun l (n, t, v) => match v with
  | none => l.mkLocalDecl ⟨n⟩ n t
  | some v => l.mkLetDecl ⟨n⟩ n t v

partial def close (vs : List Name) : List Name := Id.run do
  let mut S : NameSet := vs.foldl (·.insert ·) {}
  for (n, t, v) in ctx.reverse do
    if S.contains n then
      for x in (collectFVars (collectFVars {} t) (v.getD t)).fvarIds do S := S.insert x.name
  return ctx.filterMap fun (n, _) => if S.contains n then some n else none

def fvs (e : Expr) : List Name := ((collectFVars {} e).fvarIds.map (·.name)).toList

unsafe def assigns (cx : Cx) (vs : List Name) : EM (Array Rho) := do
  let mut rs : Array Rho := #[[]]
  for (n, t, v) in ctx do
    if !vs.contains n then continue
    let mut out := #[]
    for r in rs do
      match v with
      | some v => out := out.push ((⟨n⟩, (← V.eval cx r v []).toNS) :: r)
      | none =>
        let A ← V.force (← V.eval cx r t [])
        let xs ← (do match A with | .set xs => pure xs | A => V.samples A)
        for x in xs do out := out.push ((⟨n⟩, x.toNS) :: r)
    rs := out
    if rs.size > 200 then rs := rs[:200].toArray
  return rs

structure Res where
  good : Nat := 0
  unknown : Nat := 0
  vac : Nat := 0
  bad : Nat := 0

/-- compare the raw values under all assignments -/
unsafe def check (env : Kernel.Environment) (kind : String) (t s : Expr) (isMem : Bool) (r : Res) : IO Res := do
  let us := if t.hasLevelParam || s.hasLevelParam || (close (fvs t ++ fvs s)).any (fun n => n ∈ [`pu1, `pu2, `mm]) then [0, 1, 2] else [0]
  let mut r := r
  let mut any := false; let mut unk := false
  for u in us do
    let cx : Cx := { env, lv := [(`u, u)] }
    match (assigns cx (close (fvs t ++ fvs s))).run { fuel := 200000 } with
    | .error _ => unk := true
    | .ok (rs, _) =>
      for ρ in rs do
        any := true
        let test : EM Bool := do
          let a ← V.eval cx ρ t []
          let b ← V.eval cx ρ s []
          if isMem then V.mem a b else V.eq a b
        match test.run {} with
        | .error _ => unk := true
        | .ok (true, _) => pure ()
        | .ok (false, st) =>
          IO.println s!"BAD {kind} (u={u}, assumed={st.assumed}, vars {ρ.map (·.1.name)})\n   t = {t}\n   s = {s}"
          return { r with bad := r.bad + 1 }
  if unk then r := { r with unknown := r.unknown + 1 }
  else if any then r := { r with good := r.good + 1 }
  else r := { r with vac := r.vac + 1 }
  return r

abbrev TS := TypeChecker.State

open Lean4Lean.Primitive in
unsafe def main (args : List String) : IO UInt32 := do
  let seed := (args[0]?.bind (·.toNat?)).getD 1
  let N := (args[1]?.bind (·.toNat?)).getD 600
  let pairs := (args[2]?.bind (·.toNat?)).getD 100000
  let noise := (args[3]?.bind (·.toNat?)).getD 8
  IO.setRandSeed seed
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }, { module := `WorkDecls }] {} (trustLevel := 0)
  let kenv0 := env.toKernelEnv
  let u := Level.param `u; let pu := mkConst ``PUnit [u]
  let add (k : Kernel.Environment) (d : Declaration) : IO Kernel.Environment := match Lean4Lean.addDecl k d with
    | .ok k => pure k | .error _ => throw <| IO.userError "addDecl"
  let kenv ← add kenv0 (.inductDecl [`u] 0 [{ name := `W.U, type := .sort u, ctors := [{ name := `W.U.mk, type := mkConst `W.U [u] }] }] false)
  let kenv ← add kenv (.inductDecl [`u] 1 [{ name := `W.M, type := .forallE `x pu (.sort u) .default, ctors := [{ name := `W.M.mk, type := .forallE `x pu (.forallE `y pu (.app (mkConst `W.M [u]) (.bvar 1)) .default) .default }] }] false)
  IO.println s!"rec of W.M: {(kenv.find? `W.M.rec).map (·.type)}"
  let tc : TypeChecker.Context := { env := kenv, lctx := lctx0, lparams := [`u], fuel := { recDepth := 400, whnf := 1000, lazyDelta := 300 } }
  let st ← IO.mkRef ({} : TS)
  let run {α} (x : TypeChecker.M α) : IO (Option α) := do
    match x tc (← st.get) with
    | .ok (a, s) => st.set s; return some a
    | .error _ => return none
  let pick (xs : Array Expr) : IO Expr := do return xs[← IO.rand 0 (xs.size - 1)]!
  let mut pool : Array Expr := atoms ++ recs ++ majors ++ (ctx.map fun (n, _) => Expr.fvar ⟨n⟩).toArray
  let mut seen : Std.HashSet Expr := pool.foldl (·.insert ·) {}
  let mut ill := 0
  let nat := pool.size
  for a in pool do if (← run (TypeChecker.inferType a)).isNone then IO.println s!"atom fails {a}"
  let mut done := 0
  let mut tally : Std.HashMap Name Nat := {}
  for round in [0:4] do
    let mut tries := 0
    while pool.size < N + round * 300 && tries < 200 * N do
      tries := tries + 1
      let k ← IO.rand 0 99
      let mut new : Option Expr := none
      if k < 25 then
        let mut f ← if (← IO.rand 0 99) < 70 then pick recs else pick pool
        let mut n := 0
        for _ in [0:9] do
          let some T ← run (do TypeChecker.whnf (← TypeChecker.inferType f)) | break
          let .forallE _ d _ _ := T | break
          let mut found := false
          for _ in [0:400] do
            let a ← pick pool
            if (← IO.rand 0 9999) < noise then f := .app f a; found := true; break
            if let some true ← run (do TypeChecker.isDefEq d (← TypeChecker.inferType a)) then f := .app f a; found := true; break
          if !found then break
          n := n + 1
        if n > 0 then
          -- replace one argument by an arbitrary term
          let args := f.getAppArgs
          if args.size > 0 && (← IO.rand 0 99) < 2 * noise then
            let j ← IO.rand 0 (args.size - 1)
            f := mkAppN f.getAppFn (args.set! j (← pick pool))
          new := some f
      else if k < 72 then
        let f ← pick pool
        let some T ← run (do TypeChecker.whnf (← TypeChecker.inferType f)) | continue
        let .forallE _ d _ _ := T | continue
        for _ in [0:40] do
          let a ← pick pool
          if (← IO.rand 0 99) < noise then new := some (.app f a); break
          if let some true ← run (do TypeChecker.isDefEq d (← TypeChecker.inferType a)) then new := some (.app f a); break
      else if k < 86 then
        let b ← pick pool
        let vs := fvs b
        if vs.isEmpty then
          let d ← pick pool
          if (← run (TypeChecker.ensureType d)).isSome then new := some (if k % 2 == 0 then .lam `z d b .default else .forallE `z d b .default)
        else
          let x := vs[← IO.rand 0 (vs.length - 1)]!
          if k < 82 then new := some (lctx0.mkLambda #[.fvar ⟨x⟩] b) else new := some (lctx0.mkForall #[.fvar ⟨x⟩] b)
          if (← IO.rand 0 99) < noise then
            let d ← pick pool
            if let some (.lam n _ b bi) := new then new := some (.lam n d b bi)
      else if k < 97 then
        let s ← pick pool
        let some T ← run (do TypeChecker.whnf (← TypeChecker.inferType s)) | continue
        let .const I _ := T.getAppFn | continue
        new := some (.proj I (← IO.rand 0 1) s)
      else
        let b ← pick pool
        let v ← pick pool
        let some T ← run (TypeChecker.inferType v) | continue
        match fvs b with
        | x :: _ => new := some (.letE `l T v (b.abstract #[.fvar ⟨x⟩]) false)
        | [] => pure ()
      if let some e := new then
        if seen.contains e || e.approxDepth > 40 then continue
        let ok := (← run (TypeChecker.inferType e)).isSome
        if !ok then
          if (← IO.rand 0 99) ≥ noise then continue
          ill := ill + 1
        seen := seen.insert e
        pool := pool.push e
    IO.println s!"pool {pool.size}: atoms and variables {nat}, ill typed {ill}"
    let mut rI : Res := {}; let mut rW : Res := {}; let mut rE : Res := {}
    let mut illW := 0
    for e in pool[done:] do
      if let some T ← run (TypeChecker.inferType e) then rI ← check kenv "infer" e T true rI
      if let some e' ← run (TypeChecker.whnf e) then
        if e' != e then
          rW ← check kenv "whnf" e e' false rW
          let key := match e with
            | .proj n .. => n ++ `proj
            | _ => match e.getAppFn with | .const n _ => n | .lam .. => `beta | .proj n .. => n ++ `proj | .fvar n => n.name | _ => `other
          tally := tally.insert key (tally.getD key 0 + 1)
          if (← run (TypeChecker.inferType e)).isNone then illW := illW + 1
    IO.println s!"infer: good {rI.good}, vacuous {rI.vac}, unknown {rI.unknown}, BAD {rI.bad}"
    IO.println s!"whnf (changed): good {rW.good}, vacuous {rW.vac}, unknown {rW.unknown}, BAD {rW.bad}; ill typed {illW}"
    done := pool.size
    let mut acc := 0; let mut illE := 0
    let mut buckets : Std.HashMap Expr (Array Expr) := {}
    for e in pool do
      if let some T ← run (do TypeChecker.whnf (← TypeChecker.inferType e)) then
        buckets := buckets.insert T ((buckets.getD T #[]).push e)
    let bs := (buckets.toArray.map (·.2)).filter (·.size > 1)
    let mut eqs : Array (Expr × Expr) := #[(q(true), .fvar ⟨`lb⟩), (.fvar ⟨`lv⟩, .fvar ⟨`b⟩), (.fvar ⟨`t1⟩, .fvar ⟨`t2⟩), (.fvar ⟨`hp⟩, .fvar ⟨`hp'⟩)]
    let mut tested := 0
    let mut seenP : Std.HashSet (Expr × Expr) := {}
    for i in [0:pairs] do
      let k ← IO.rand 0 99
      let mut t := q(true); let mut s := q(true)
      if k < 10 || i < 100 then t ← pick pool; s ← pick pool
      else if k < 55 then
        let b := bs[← IO.rand 0 (bs.size - 1)]!
        t ← pick b; s ← pick b
      else
        let (a, a') := eqs[← IO.rand 0 (eqs.size - 1)]!
        let e ← pick pool
        let vs := fvs e
        if vs.isEmpty then continue
        let x := vs[← IO.rand 0 (vs.length - 1)]!
        t := e.replaceFVar (.fvar ⟨x⟩) a; s := e.replaceFVar (.fvar ⟨x⟩) a'
        if k > 90 then
          -- reduce one side and abstract
          if let some s' ← run (TypeChecker.whnf s) then s := s'
        if k % 3 = 0 then
          let y := (fvs t ++ fvs s)
          if !y.isEmpty then
            let y := y[← IO.rand 0 (y.length - 1)]!
            t := lctx0.mkLambda #[.fvar ⟨y⟩] t; s := lctx0.mkLambda #[.fvar ⟨y⟩] s
      if t == s || seenP.contains (t, s) then continue
      seenP := seenP.insert (t, s)
      tested := tested + 1
      if let some true ← run (TypeChecker.isDefEq t s) then
        acc := acc + 1
        if t.approxDepth < 12 && s.approxDepth < 12 then eqs := eqs.push (t, s)
        if (← run (TypeChecker.inferType t)).isNone || (← run (TypeChecker.inferType s)).isNone then illE := illE + 1
        rE ← check kenv "defeq" t s false rE
    IO.println s!"defeq tested {tested}, accepted {acc} (with an ill typed side {illE}): good {rE.good}, vacuous {rE.vac}, unknown {rE.unknown}, BAD {rE.bad}"
  IO.println s!"reduced heads {tally.toArray.qsort (fun a b => a.1.toString < b.1.toString)}"
  return 0
