import Erdos1167

/-!
Run `lake env lean Dependencies.lean` after `lake build`. This file follows all constants on which the main theorems depend (through types and proofs), and prints:
how many they are, the nested inductive types among them, the axioms, the opaque constants, and the unsafe inductive types.
It is used in section 3 of `proof.md`: the published proof that Lean is sound does not treat nested inductive types; the only one that occurs here is `Lean.Syntax`.
-/
open Lean

partial def depClosure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then depClosure env rest seen else
    match env.find? n with
    | none => depClosure env rest seen
    | some c =>
      let used := c.type.getUsedConstants.toList ++ (match c.value? (allowOpaque := true) with | some v => v.getUsedConstants.toList | none => [])
      let extra := match c with
        | .inductInfo i => i.ctors ++ i.all ++ [mkRecName n]
        | .ctorInfo i => [i.induct]
        | .recInfo i => i.all ++ (i.rules.map (·.ctor)) ++ (i.rules.flatMap fun r => r.rhs.getUsedConstants.toList)
        | _ => []
      depClosure env (used ++ extra ++ rest) (seen.insert n)

run_cmd do
  let env ← getEnv
  let roots := [``Erdos1167.statement_of_gch_of_square, ``Erdos1167.directed_closed, ``Erdos1167.frames_nonempty, ``Erdos1167.exists_highCof_gt, ``Erdos1167.forces_isGen,
    ``Erdos1167.ground_rows, ``Erdos1167.ground_step, ``Erdos1167.theorem_V, ``Erdos1167.CoherentSeq.dense_decide, ``Erdos1167.CoherentSeq.limit_cardinal, ``Erdos1167.CoherentSeq.exists_club,
    ``Erdos1167.CoherentSeq.nonempty_cnd, ``Erdos1167.CoherentSeq.mk_cnd_top_le, ``Erdos1167.MagidorExtension.relations, ``Erdos1167.MagidorExtension.not_statement,
    ``Erdos1167.Passages.exists_cohenExtension, ``Erdos1167.Passages.exists_magidorExtension]
  let s := depClosure env roots {}
  let mut nested := #[]
  let mut ax := #[]
  let mut opq := #[]
  let mut bad := #[]
  for n in s.toList do
    match env.find? n with
    | some (.inductInfo i) => if i.numNested > 0 then nested := nested.push n
                              if i.isUnsafe then bad := bad.push n
    | some (.axiomInfo _) => ax := ax.push n
    | some (.opaqueInfo _) => opq := opq.push n
    | _ => pure ()
  logInfo m!"constants {s.size}\nnested {nested}\naxioms {ax}\nopaque {opq}\nunsafe {bad}"
