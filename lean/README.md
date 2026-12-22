# Lean files for Erdős Problem #1167

Lean 4.34.1 and Mathlib v4.34.1. About 12,500 lines, no `sorry`, no axioms except `propext`, `Classical.choice`, `Quot.sound`. The statement of the problem is copied from Formal Conjectures, commit `e67fd72` (which uses v4.36.0).

```
lake exe cache get           # downloads the compiled Mathlib
lake build                   # a few minutes
lake env lean Check.lean     # restates the main theorems and prints their axioms
lake env lean Dependencies.lean   # counts the constants on which they depend, and lists the nested inductive types
```

How the theorems are used is explained in [`../proof.md`](../proof.md).

## What has to be read by a person

The proofs are checked by Lean. A referee has to read the definitions below, the statements in `Check.lean` (does each of them say what sections 4 and 5 of `proof.md` use?), and sections 3, 4 and 5 of `proof.md`.

| Definition | File | Meaning |
|---|---|---|
| `cardinalPartitionRel`, `Statement` | `Partition.lean` | copied from Formal Conjectures |
| `GCH`, `Singular`, `IsLimPt`, `Square` | `Stepping.lean` | GCH; singular cardinals; Jensen's `□_κ` |
| `PName`, `PName.Val` | `Basic.lean` | a name for an element of a set `S`; "`p` forces the value `s`" |
| `Cond`, `Cond.Dec` | `Basic.lean` | Cohen conditions: partial functions `B → {0,1}` of size `< λ` (the values outside the domain do not matter); "`p` decides a bit" |
| `IsFrame`, `ForcesCaptures`, `SamePos`, `expn`, `frames` | `Basic.lean`, `Ground.lean` | used in the theorems about `V₀` |
| `HighCof`, `CohenExtension` | `CohenExt.lean` | what is used about `V = V₀[g]` |
| `SupercompactUpTo` | `Supercompact.lean` | `λ` is `ρ`-supercompact: normal fine measures on `P_λ(X)` for all `X` of size at most `ρ` |
| `bethOmega` | `Solovay.lean` | `ℶ_ω(λ)`, the supremum of `λ, 2^λ, 2^{2^λ}, …` |
| `CoherentSeq`, `cardBelow`, `O`, `Big`, `Next`, `Adm`, `Cnd` | `Coherent.lean`, `Magidor.lean` | coherent sequences of normal ultrafilters, and Magidor's forcing. (Only what is proved about `C.Cnd ⊤` is used, so an error here could not make the result false.) |
| `Colour`, `Forces` | `TheoremA.lean`, `MainV.lean` | "`p` forces that there is a homogeneous set", as a statement about names |
| `MagidorExtension` | `MagidorExt.lean` | what is used about `W = V[G]` |

## The files

**Theorem A**

| File | Content |
|---|---|
| `Basic.lean` | definitions |
| `ErdosRado.lean` | the Erdős–Rado theorem for all finite exponents |
| `Frames.lean` | the Cohen part: frames are generic, and names of functions are captured after thinning out |
| `Ground.lean` | the theorems that are applied in `V₀` |
| `CohenExt.lean` | from `V₀` to `V`: the principle `CohenClass` |
| `Typical.lean` | converging ultrafilters, transfer, typical points |
| `Names.lean`, `Levels.lean`, `Clusters.lean`, `Positive.lean` | the positive relation, for every forcing with the properties of Magidor's forcing (`MagidorSystem`) |
| `Coherent.lean`, `Magidor.lean`, `MagidorPure.lean`, `MagidorIndex.lean`, `MagidorInstance.lean` | Magidor's forcing: conditions, pure decision, no new sequences, the generic club; it is a `MagidorSystem` |
| `Supercompact.lean` | sufficiently supercompact cardinals extend complete filters to complete ultrafilters, and carry coherent sequences |
| `Solovay.lean` | below a `ℶ_ω(λ)⁺`-supercompact cardinal `λ` there is `μ` with `cf μ = ω` and `2^μ = μ⁺` |
| `MainV.lean` | the theorem about `V`, for a given `CohenClass` |
| `LastModel.lean` | Magidor's forcing is not empty and has at most `2^λ` conditions; `λ` remains a limit cardinal; the generic club |
| `Partition.lean`, `Pairs.lean` | the statement of the problem; the negative relation for pairs |
| `MagidorExt.lean` | from `V` to `W`: the two relations, and the statement fails |
| `TheoremA.lean` | the theorem that is applied in `V` |
| `Passages.lean` | a control of sections 4.4 and 5.3 of `proof.md`: the two structures exist if a list of facts about the extension holds |

**Theorem B**

| File | Content |
|---|---|
| `Stepping.lean` | GCH, `□_κ`, and the statements of the facts (K1)–(K3), (K5)–(K7) from EHMR84 |
| `PairTools1.lean`, `PairTools2.lean` | Ramsey, Erdős–Dushnik–Miller, ramification, and other tools for pairs |
| `Delta.lean` | the function `δ` of EHMR84, section 23 |
| `StepUpA.lean`, `StepUpB.lean`, `StepSimple.lean` | proofs of (K1)–(K7), that is, the cases of EHMR84, Lemma 24.1, that are used, and three more facts |
| `Cases.lean` | the case analysis under GCH |
| `SquareCase.lean` | the last case, from `□_κ` |
| `MainB.lean` | Theorem B |
