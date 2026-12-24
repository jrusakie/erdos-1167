import Enlace.Todos

/-!
# The axioms of all declarations

Run `lake env lean AxiomAudit.lean` in the folder `lean/` after `lake build`.

The program goes through every constant that is declared in a module of this project or of `vendor/`, and collects the axioms on which it depends, through types, values, constructors
and recursion rules, down to the constants of Lean and Mathlib. The command fails (exit code 1) if

* a constant depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`;
* one of these modules declares an axiom, or an unsafe or partial constant (except as follows);
* there is a `.lean` file in the folder of a library whose module is not imported here, or a folder in `lean/` or `lean/vendor/` that does not belong to a library;
* a control does not behave as expected.

For some recursive definitions `f` the compiler of Lean adds a copy `f._unsafe_rec`, which calls itself and is marked as unsafe or partial. These copies are left out and counted; the command fails if a
constant that is audited, or one on which it depends, uses such a copy. (The kernel does not permit this either.)
-/

open Lean

namespace AxiomAudit

def allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The libraries of `lakefile.toml`, with their source folders. -/
def libraries : Array (Name × System.FilePath) :=
  #[(`Erdos1167, "."), (`Transfer, "."), (`FirstOrder, "."), (`OAI, "vendor"), (`ForcingToolkit, "vendor"),
    (`Puente, "vendor"), (`Certificado, "."), (`Enlace, "."), (`Fragmento, ".")]

/-- The constants on which `c` depends directly. The type of an inductive type is taken together with the types of its constructors, and its own names are left out;
so the relation has no cycles. -/
def uses (env : Environment) (c : ConstantInfo) : Array Name := Id.run do
  let mut out := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  match c with
  | .inductInfo i =>
    for t in i.all do
      if let some (.inductInfo j) := env.find? t then
        out := out ++ j.type.getUsedConstants
        for k in j.ctors do
          if let some d := env.find? k then out := out ++ d.type.getUsedConstants
    return out.filter fun n => !i.all.contains n
  | .recInfo i =>
    for r in i.rules do out := out ++ r.rhs.getUsedConstants
    return out.filter fun n => n != i.name && !(match env.find? n with | some (.recInfo j) => j.all == i.all | _ => false)
  | _ => return out

abbrev Memo := Std.HashMap Name (Array Name)

/-- The axioms on which the constants in `todo` depend. The table `memo` contains the constants that are finished. -/
partial def visit (env : Environment) (todo : Array Name) (memo : Memo) : Except String Memo := Id.run do
  let mut memo := memo
  let mut stack : Array (Name × Option (Array Name)) := todo.map (·, none)
  let mut opened : NameSet := {}
  while h : stack.size > 0 do
    let (n, us?) := stack[stack.size - 1]
    stack := stack.pop
    if memo.contains n then continue
    let some c := env.find? n | return .error s!"unknown constant {n}"
    match us? with
    | none =>
      if opened.contains n then return .error s!"cycle through {n}"
      opened := opened.insert n
      let us := uses env c
      stack := stack.push (n, some us)
      for u in us do unless memo.contains u do stack := stack.push (u, none)
    | some us =>
      let mut ax : Array Name := if c matches .axiomInfo _ then #[n] else #[]
      for u in us do
        let some as := memo[u]? | return .error s!"{u} is not finished, but {n} uses it"
        for a in as do unless ax.contains a do ax := ax.push a
      memo := memo.insert n ax
  return .ok memo

/-- The reasons to reject the constants `names`. -/
def problems (env : Environment) (names : Array Name) : Except String (Array String × Memo) := do
  let memo ← visit env names {}
  let mut out := #[]
  for n in names do
    let some c := env.find? n | throw s!"unknown constant {n}"
    if c matches .axiomInfo _ then out := out.push s!"{n} is an axiom"
    if c.isUnsafe then out := out.push s!"{n} is unsafe"
    if c.isPartial then out := out.push s!"{n} is partial"
    let some as := memo[n]? | throw s!"{n} was not visited"
    for a in as do unless allowed.contains a do out := out.push s!"{n} depends on the axiom {a}"
  return (out, memo)

/-- The modules of the `.lean` files of a library. -/
def sourceModules (lib : Name) (dir : System.FilePath) : IO (Array Name) := do
  let root := dir / lib.toString
  let mut files := #[]
  if ← (root.withExtension "lean").pathExists then files := files.push (root.withExtension "lean")
  if ← root.isDir then files := files ++ (← root.walkDir).filter (·.extension == some "lean")
  return files.map fun f =>
    let parts := (f.withExtension "").components.filter fun s => s != "." && s != dir.toString
    parts.foldl (fun n s => .str n s) .anonymous

/-! ### Controls -/

/-- In a copy of the environment, `decls` are added and the constant `n` is audited. -/
def rejected (n : Name) (decls : List Declaration) : CoreM (Array String) := withoutModifyingEnv do
  for d in decls do addDecl d
  match problems (← getEnv) #[n] with
  | .ok (out, _) => return out
  | .error e => throwError e

run_cmd Elab.Command.liftCoreM do
  let false_ : Expr := .const ``False []
  let thm (n : Name) (v : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type := false_, value := v }
  let bad := mkApp2 (.const ``sorryAx [.zero]) false_ (.const ``Bool.false [])
  -- a proof of `False` from `sorryAx`; a theorem that uses this proof; an axiom; a theorem that uses it; an unsafe definition
  let a ← rejected `Control1 [thm `Control1 bad]
  let b ← rejected `Control2 [thm `Control1 bad, thm `Control2 (.const `Control1 [])]
  let c ← rejected `Control3 [.axiomDecl { name := `Control3, levelParams := [], type := false_, isUnsafe := false }]
  let d ← rejected `Control4 [.axiomDecl { name := `Control3, levelParams := [], type := false_, isUnsafe := false }, thm `Control4 (.const `Control3 [])]
  let e ← rejected `Control5 [.defnDecl { name := `Control5, levelParams := [], type := .const ``Nat [], value := mkNatLit 0, hints := .opaque, safety := .unsafe }]
  -- The installed version contains two evaluation postulates. Add a typed alias for
  -- each in a temporary environment. No native computation is invoked.
  for (n, original) in [(`ControlBool, ``Lean.ofReduceBool), (`ControlNat, ``Lean.ofReduceNat)] do
    let i ← getConstInfo original
    let damage ← rejected n [.thmDecl { name := n, levelParams := [], type := i.type, value := .const original [] }]
    logInfo m!"native controls: {damage}"
    unless damage.any (fun s => s.contains original.toString) do
      throwError "native evaluation dependency not rejected"
  -- a theorem of Mathlib that uses all three allowed axioms must be accepted
  let f ← rejected ``Cardinal.mul_eq_self []
  logInfo m!"controls, must be rejected: {a}, {b}, {c}, {d}, {e}\ncontrol, must be accepted: {f}"
  if #[a, b, c, d, e].any (·.isEmpty) || !f.isEmpty then throwError "a control failed"

/-! ### The audit -/

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut mods := 0; let mut names : Array Name := #[]; let mut seen : NameSet := {}
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if libraries.any (·.1.isPrefixOf m) then
      mods := mods + 1
      seen := seen.insert m
      names := names ++ env.header.moduleData[i]!.constNames
  let mut out : Array String := #[]
  for dir in ([".", "vendor"] : List System.FilePath) do
    for e in ← dir.readDir do
      if ← e.path.isDir then
        unless [".lake", "vendor"].contains e.fileName || libraries.any (·.1.toString == e.fileName) do out := out.push s!"the folder {e.path} does not belong to a library"
  let mut files := 0
  for (lib, dir) in libraries do
    let ms ← sourceModules lib dir
    if ms.isEmpty then out := out.push s!"no source file of {lib} was found; run this file in the folder lean/"
    files := files + ms.size
    for m in ms do unless seen.contains m do out := out.push s!"the module {m} is not imported"
  if files != mods then out := out.push s!"{files} source files, but {mods} modules"
  let isCopy (n : Name) : Bool := match n with
    | .str f "_unsafe_rec" => names.contains f && (env.find? n).any fun c => c.isUnsafe || c.isPartial
    | _ => false
  let copies := names.filter isCopy
  names := names.filter fun n => !isCopy n
  match problems env names with
  | .error e => throwError e
  | .ok (rej, memo) =>
    out := out ++ rej
    for n in copies do if memo.contains n then out := out.push s!"{n} is used"
    logInfo m!"copies `f._unsafe_rec` made by the compiler, not used by any other constant: {copies.size}"
    let thms := names.filter fun n => match env.find? n with | some (.thmInfo _) => true | _ => false
    let count (a : Name) := (names.filter fun n => (memo.getD n #[]).contains a).size
    logInfo m!"modules {mods}, constants {names.size}, theorems {thms.size}; constants visited, with those of Lean and Mathlib: {memo.size}"
    logInfo m!"constants that depend on {(allowed.map fun a => s!"{a}: {count a}").toList}, on no axiom: {(names.filter fun n => (memo.getD n #[]).isEmpty).size}"
    if thms.isEmpty then out := out.push "no theorems"
  unless out.isEmpty do throwError "rejected:\n{"\n".intercalate (out.toList.take 50)}"
  logInfo "result: nothing was rejected"

end AxiomAudit
