# Lean files for Erdős Problem #1167

Lean 4.34.1 and Mathlib v4.34.1 (the versions of Formal Conjectures). About 12,000 lines, no `sorry`, no axioms except `propext`, `Classical.choice`, `Quot.sound`.

```
lake exe cache get           # downloads the compiled Mathlib
lake build                   # a few minutes
lake env lean Check.lean     # restates the main theorems and prints their axioms
```

How the theorems are used is explained in [`../proof.md`](../proof.md).

## What has to be read by a person

The proofs are checked by Lean. A referee has to read the definitions that occur in the main theorems, and sections 4 and 5 of `proof.md`.

| Definition | File | Meaning |
|---|---|---|
| `cardinalPartitionRel`, `Statement` | `Partition.lean` | copied from Formal Conjectures |
| `GCH`, `Singular`, `Square` | `Stepping.lean` | GCH; singular cardinals; Jensen's `□_κ` |
| `PName` | `Basic.lean` | a name for an element of a set `S` |
| `Cond` | `Basic.lean` | Cohen conditions: partial functions `B → {0,1}` of size `< λ` |
| `IsFrame`, `ForcesCaptures`, `SamePos`, `expn` | `Basic.lean` | used in the theorems about `V₀` |
| `HighCof`, `CohenExtension` | `CohenExt.lean` | what is used about `V = V₀[g]` |
| `Supercompact` | `Supercompact.lean` | normal fine measures on `P_λ(X)` for all `X` |
| `CoherentSeq` | `Coherent.lean` | coherent sequences of normal ultrafilters |
| `Adm`, `Cnd` | `Magidor.lean` | Magidor's forcing |
| `Forces` | `MainV.lean` | "`p` forces that there is a homogeneous set", as a statement about names |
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
| `Supercompact.lean` | supercompact cardinals are strongly compact and carry coherent sequences |
| `Solovay.lean` | below a supercompact cardinal there is `μ` with `cf μ = ω` and `2^μ = μ⁺` |
| `MainV.lean` | the theorem about `V`, for a given `CohenClass` |
| `LastModel.lean` | `λ` remains a limit cardinal; the generic club |
| `Partition.lean`, `Pairs.lean` | the statement of the problem; the negative relation for pairs |
| `MagidorExt.lean` | from `V` to `W`: the statement fails |
| `TheoremA.lean` | the theorem that is applied in `V` |

**Theorem B**

| File | Content |
|---|---|
| `Stepping.lean` | GCH, `□_κ`, and the statements of the facts (K1)–(K7) from EHMR84 |
| `PairTools1.lean`, `PairTools2.lean` | Ramsey, Erdős–Dushnik–Miller, ramification, and other tools for pairs |
| `Delta.lean` | the function `δ` of EHMR84, section 23 |
| `StepUpA.lean`, `StepUpB.lean`, `StepSimple.lean` | proofs of (K1)–(K7), that is, the cases of EHMR84, Lemma 24.1, that are used, and three more facts |
| `Cases.lean` | the case analysis under GCH |
| `SquareCase.lean` | the last case, from `□_κ` |
| `MainB.lean` | Theorem B |
