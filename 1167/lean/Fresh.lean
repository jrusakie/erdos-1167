import Enlace.Todos
import Lean.Replay

/-!
Independent extraction of direct, labelled references from the compiled
environment. The original objects (including autoParam and optParam)
are submitted unchanged to the same replay function as leanchecker, in
an empty kernel environment. This file is a verifier, never an import of
a mathematical declaration. Run with CERTIFICATE_GRAPH set to a fresh folder.
-/

open Lean
namespace CertificateAudit

def mandatory : List Name := [
  ``Erdos1167.Certificate.independence_of_zfc,
  ``Erdos1167.Certificate.joint_relative_consistency,
  ``Erdos1167.Certificate.positive_relative_consistency,
  ``Erdos1167.Certificate.negative_relative_consistency,
  ``Erdos1167.Certificate.positive_nonrefutability,
  ``Erdos1167.Certificate.Finite.independence,
  ``Erdos1167.Certificate.Finite.joint,
  ``Erdos1167.Certificate.Finite.negative,
  ``Erdos1167.Certificate.Finite.no_gch,
  ``Erdos1167.Certificate.Finite.retained,
  ``Erdos1167.Certificate.Finite.not_forced,
  ``Erdos1167.Certificate.Local.negative,
  ``Erdos1167.Certificate.Local.joint,
  ``Erdos1167.Certificate.Local.independence]

def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "postulate"

abbrev Edges := Array (String × Name)

def direct (tag : String) (e : Expr) : Edges := Id.run do
  -- In this version Lean.Expr.getUsedConstants includes the structure
  -- name of every projection. Also record literal primitives explicitly.
  let mut refs := e.getUsedConstants.map (tag, ·)
  if (e.find? fun | .lit (.natVal _) => true | _ => false).isSome then
    refs := refs ++ #[``Nat, ``Nat.zero, ``Nat.succ].map ("nat-literal", ·)
  if (e.find? fun | .lit (.strVal _) => true | _ => false).isSome then
    refs := refs ++ #[``String, ``String.ofList, ``Char.ofNat, ``List.cons, ``List.nil].map ("str-literal", ·)
  return refs

def edges (c : ConstantInfo) : Edges := Id.run do
  let mut out := direct "type" c.type
  if let some v := c.value? (allowOpaque := true) then out := out ++ direct "value" v
  match c with
  | .inductInfo i =>
    out := out ++ i.ctors.toArray.map ("constructor", ·) ++ i.all.toArray.map ("group", ·)
    out := out.push ("recursor",mkRecName i.name)
  | .ctorInfo i => out := out.push ("inductive",i.induct)
  | .recInfo i =>
    out := out ++ i.all.toArray.map ("group", ·)
    for r in i.rules do
      out := out.push ("rule-constructor",r.ctor) ++ direct "rule" r.rhs
  | .quotInfo _ =>
    out := out ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq].map ("quotient", ·)
  | _ => pure ()
  return out

def allowed : List Name := [``propext,``Classical.choice,``Quot.sound]

def arguments (env : Environment) (n : Name) : CoreM Unit := do
  let some (.thmInfo t) := env.find? n | throwError "expected theorem {n}"
  let .forallE _ _ b .default := t.type | throwError "not an explicit implication {n}"
  if b.hasLooseBVars || !t.levelParams.isEmpty then throwError "extra parameters in {n}"
  -- Nonrefutability is a negation in the consequent, not an
  -- additional implicit hypothesis.
  if b.isForall then throwError "extra binder in {n}"
  logInfo m!"BINDER {n} levels=0 explicit=1 implicit=0 instances=0"

def change : Expr → Option Expr
  | .lam n t b bi => (change b).map (fun r => Expr.lam n t r bi)
  | .app (.app f (.bvar 0)) (.bvar 1) => some (.app (.app f (.bvar 1)) (.bvar 1))
  | _ => none

def test (env : Kernel.Environment) (n : Name) (typeTest : Bool) : IO Unit := do
  let some (.thmInfo t) := env.find? n | throw <| IO.userError s!"missing control theorem {n}"
  let name := n ++ `testCopy
  let copy := { t with name := name, all := [name] }
  -- Both trials see the same immutable environment.
  match env.addDeclCore 0 0 (.thmDecl copy) (cancelTk? := none) with
  | .error _ => throw <| IO.userError s!"valid control failed {n}"
  | .ok _ => IO.println s!"VALID {n}"
  let bad ← if typeTest then pure { copy with type := .const ``False [] } else do
    let some v := change t.value | throw <| IO.userError s!"control shape {n} {t.value}"
    pure { copy with value := v }
  match env.addDeclCore 0 0 (.thmDecl bad) (cancelTk? := none) with
  | .error (.declTypeMismatch ..) =>
    unless typeTest do throw <| IO.userError s!"unexpected declaration error in {n}"
    IO.println s!"REJECTED {n} declTypeMismatch"
  | .error (.appTypeMismatch ..) =>
    if typeTest then throw <| IO.userError s!"unexpected application error in {n}"
    IO.println s!"REJECTED {n} appTypeMismatch"
  | .error _ => throw <| IO.userError s!"different rejection {n}"
  | .ok _ => throw <| IO.userError s!"invalid declaration accepted {n}"

def audit (dir : System.FilePath) : CoreM Unit := do
  let env ← getEnv
  let roots := (← IO.FS.readFile "../checker/roots.txt").splitOn "\n" |>.filterMap fun s =>
    if s.trimAscii.isEmpty then none else some s.trimAscii.toString.toName
  unless roots.length == roots.eraseDups.length do throwError "duplicate root"
  for n in mandatory do
    unless roots.contains n do throwError "MISSING REQUIRED ROOT {n}"
    arguments env n
  for n in roots do
    let some (.thmInfo _) := env.find? n | throwError "not a theorem {n}"
  let nodes ← IO.FS.Handle.mk (dir / "nodes.tsv") .write
  let arcs ← IO.FS.Handle.mk (dir / "edges.tsv") .write
  nodes.putStrLn "name\tmodule\tkind\tinstance\tclass\tlevels"
  arcs.putStrLn "from\trole\tto"
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut names : NameSet := {}
  let mut count := 0
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some c := env.find? n | throwError "missing dependency {n}"
    if c.isUnsafe || c.isPartial then throwError "untrusted definition {n}"
    if c matches .axiomInfo _ then
      unless allowed.contains n do throwError "unapproved postulate {n}"
      axioms := axioms.push n
    if ["Lean.ofReduceBool","Lean.ofReduceNat","Lean.reduceBool","Lean.reduceNat","sorryAx"].contains n.toString then
      throwError "forbidden dependency {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing module of {n}"
    let moduleName := env.header.moduleNames[idx]!
    nodes.putStrLn s!"{n}\t{moduleName}\t{kind c}\t{Meta.isInstanceCore env n}\t{isClass env n}\t{c.levelParams.length}"
    names := names.insert n
    seen := seen.insert n c
    for (role,m) in edges c do
      arcs.putStrLn s!"{n}\t{role}\t{m}"
      count := count + 1
      todo := m :: todo
  nodes.flush
  arcs.flush
  IO.println s!"GRAPH roots={roots.length} declarations={seen.size} references={count} postulates={axioms}"
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay seen
  for n in names.toList do
    unless (fresh.find? n).isSome do throwError "not regenerated {n}"
  for n in roots do
    let some (.thmInfo t) := fresh.find? n | throwError "unreplayed theorem {n}"
    let some (.thmInfo u) := env.find? n | throwError "missing original {n}"
    unless t == u do throwError "changed theorem {n}"
    IO.println s!"REPLAYED {n}"
  test fresh ``Erdos1167.Certificate.independence_of_zfc true
  test fresh ``Erdos1167.Certificate.weaken_consistency false
  IO.println s!"FRESH OK roots={roots.length} declarations={seen.size}"

run_cmd Elab.Command.liftCoreM do
  let some dir ← IO.getEnv "CERTIFICATE_GRAPH" | throwError "set CERTIFICATE_GRAPH for the graph files"
  audit dir

end CertificateAudit
