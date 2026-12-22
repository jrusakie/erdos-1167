# Erdős Problem #1167 is independent of ZFC (if supercompact cardinals are consistent)

This file is the proof. It has two kinds of steps:

* **[Lean]** a theorem that is proved in the Lean 4 project [`lean/`](lean/) of this repository, without `sorry` and with
  no axioms except the three standard ones (`propext`, `Classical.choice`, `Quot.sound`). All the combinatorics, and everything
  about Magidor's forcing, is of this kind.
* **[text]** a step from one model of set theory to the next. These steps are written out in full in sections 4 and 5
  (about two pages). They use only: a generic filter meets the dense sets of the ground model; a closed forcing adds no
  small sets; and four quoted theorems (Laver, Gödel, Jensen, and the interpretation of Lean in ZFC with inaccessible cardinals).

[`counterexample.md`](counterexample.md) and [`positive.md`](positive.md) explain the same two proofs in the usual
mathematical style. They are not needed to check the result.

## 1. The question

Let `2 ≤ r < ω`, let `λ` be an infinite cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`) be cardinals. Problem #1167
(Erdős, Hajnal and Rado) asks whether

> `2^λ → (κ_α+1)^{r+1}_{α<γ}` implies `λ → (κ_α)^r_{α<γ}`.

Here `+` is cardinal addition, so `κ+1 = κ` for infinite `κ`. The Lean definition `Erdos1167.Statement`
([`Partition.lean`](lean/Erdos1167/Partition.lean)) is a copy of the statement `erdos_1167` of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1167.lean),
with a copy of its definition `cardinalPartitionRel`.

## 2. The answer

**Theorem B.** GCH and Jensen's principle `□_κ` for all singular cardinals `κ` imply `Statement`. In particular, `Statement`
holds if `V = L`. So ZFC does not refute it.

**Theorem A.** If a supercompact cardinal is consistent, then `Statement` can fail, already for `r = 2`: there is a model `W` of ZFC
with a singular limit cardinal `λ` such that

> `λ ↛ (λ, (3)_ω)²`  and  `2^λ → (λ, (4)_ω)³`

(one target `λ` and `ω` targets equal to `3`; note `λ+1 = λ` and `3+1 = 4`). So ZFC does not prove `Statement`.

The precise large cardinal hypothesis is (H) in section 3.

## 3. What is proved in Lean, and how it is applied

### Theorem B is one Lean theorem

```lean
theorem statement_of_gch_of_square (hG : GCH.{u}) (hsq : ∀ κ : Cardinal.{u}, Singular κ → Square κ) : Statement.{u}
```

([`MainB.lean`](lean/Erdos1167/MainB.lean); the definitions `GCH`, `Singular`, `Square` are in [`Stepping.lean`](lean/Erdos1167/Stepping.lean).)
All facts from the book of Erdős, Hajnal, Máté and Rado (EHMR84) that are used, including the cases of their Lemma 24.1, are proved in Lean.
By theorems of Gödel and Jensen, the constructible universe satisfies GCH and `□_κ` for all infinite cardinals `κ`. So `Statement` holds there.

### Theorem A is a chain of Lean theorems, each applied in its own model

`V₀ ⊆ V = V₀[g] ⊆ W = V[G]`: add many Cohen subsets of a supercompact cardinal `λ`, and then make `λ` singular of cofinality `χ` by Magidor's forcing.

| Model | Lean theorem | What it says |
|---|---|---|
| `V₀` | [`Ground.lean`](lean/Erdos1167/Ground.lean): `directed_closed`, `frames_nonempty`, `exists_highCof_gt`, `forces_isGen`, `ground_step`, `ground_rows` | certain sets of Cohen conditions are dense; every name for a function is "captured" after thinning out |
| `V` | [`TheoremA.lean`](lean/Erdos1167/TheoremA.lean): `theorem_V` | there are cardinals `μ` and `χ = μ⁺`, and a coherent sequence `C`, such that every condition of Magidor's forcing `C.Cnd ⊤` has an extension that forces: there is a homogeneous set as in `2^λ → (λ,(4)_ω)³` |
| `V` | [`MagidorPure.lean`](lean/Erdos1167/MagidorPure.lean): `dense_decide`; [`LastModel.lean`](lean/Erdos1167/LastModel.lean): `limit_cardinal`, `exists_club` | Magidor's forcing adds no functions on `χ`; `λ` remains a limit cardinal; there is a generic club of type `χ` in `λ` |
| `W` | [`MagidorExt.lean`](lean/Erdos1167/MagidorExt.lean): `MagidorExtension.not_statement` | `Statement` fails |

The two passages `V₀ → V` and `V → W` are stated as two Lean structures, `CohenExtension` and `MagidorExtension`. They are
lists of simple properties of a generic filter. Sections 4 and 5 check that they exist, field by field.

### How a theorem of Lean is applied to a model

By Carneiro (*The type theory of Lean*, 2019), if `θ₀ < θ₁ < …` are inaccessible cardinals, then Lean, with its three standard axioms, is sound for the
interpretation of `Type n` as `V_{θ_n}`. So a theorem about `Type 0` is true for all sets of rank `< θ₀`. We assume

> **(H)** "ZFC + there is a supercompact cardinal, and infinitely many inaccessible cardinals above it" is consistent.

Then all models below have such cardinals `θ_n` above `λ`: forcing notions of size `< θ₀` do not destroy them. In a model `M` we apply the theorems of Lean to the
sets of rank `< θ₀`, and we do not mention this again. In particular a "function" or "set" of Lean is a function or a set *of the model `M`*.

(The inaccessible cardinals are needed only for this literal use of Lean. The proof in [`counterexample.md`](counterexample.md) is an ordinary proof in ZFC and uses only a supercompact cardinal.)

## 4. From `V₀` to `V` [text]

**4.1. The model `V₀`.** By Laver (Israel J. Math. 29, 1978) and (H) there is a model `V₀` with a cardinal `λ` that is supercompact, and that remains supercompact after every
`λ`-directed closed forcing. In `V₀` let `ν₀ = 2^{2^λ}`, let `ν_{n+1}` be the five times iterated exponential of `ν_n`, and let `W_n` be the ordinal `(ν_n)⁺` (`n < ω`). Let `K = W_3`, `L = λ`, and let `B` be a set
of size `|K|`. Let `row : K × L → B` be injective.

**4.2. The forcing.** `Cond B λ` is the set of all partial functions from `B` to `{0,1}` with a domain of size `< λ`, ordered by extension. It is `λ`-directed closed (`directed_closed`). Let `g` be generic over
`V₀`, and `V = V₀[g]`. So `λ` is supercompact in `V`; in particular it is regular, uncountable and a strong limit. Since the forcing is `< λ`-closed:

> (1) every function in `V` from a set of size `< λ` in `V₀` to a set in `V₀` belongs to `V₀`.

**4.3. Names.** For a preorder `P` and a set `S`, a `PName P S` is a relation `p ⊩ s` between elements of `P` and of `S` that is monotone (`q ≤ p ⊩ s` implies `q ⊩ s`), functional (`p ⊩ s` and `p ⊩ s'` imply `s = s'`),
and dense (every `p` has some `q ≤ p` and `s` with `q ⊩ s`). (`τ.forces p s` in Lean.) We use the following in both extensions. Let `P` be in a model `M`, `G ⊆ P` generic over `M`, `X, S ∈ M` and `f : X → S` in `M[G]`.

> (2) There is a function `c ∈ M` from `X` to `PName P S` such that for every `t ∈ X` some `q ∈ G` satisfies `(c t).forces q (f t)`.

*Proof.* Let `ḟ` be a name of `f`, and let `p₀ ∈ G` force `ḟ : X → S`. Fix `s₀ ∈ S`. Let `(c t).forces q s` if either `q ≤ p₀` and `q` forces `ḟ(t) = s`, or `q` is incompatible with `p₀` and `s = s₀`. ∎

> (3) If `D ∈ M` is dense below some `p ∈ G`, then for every `p' ∈ G` there is `q ∈ G ∩ D` with `q ≤ p'`.

**4.4. The structure `CohenExtension K L B` exists in `V`.** (Definition: [`CohenExt.lean`](lean/Erdos1167/CohenExt.lean).) Let `Fr n` be the set of all pairs `(f, pt) ∈ V₀` such that `f : W_n → K` is strictly increasing and `pt` is a frame on `W_n`,
that is, the set `frames K L B (W n)` *of the model `V₀`*. Let `G = g`. The fields:

* `dir`: `g` is a filter.
* `small`: let `S ⊆ B` in `V`, `|S| < λ`. By (1), `S ∈ V₀`. The conditions whose domain contains `S` are dense.
* `row_ne`: by `ground_rows` the conditions as in this field are dense, for given `y ≠ y'`.
* `nonempty`: `frames_nonempty`, applied in `V₀`.
* `lim`: `HighCof L y` says that every set of fewer than `λ` elements below `y` is bounded below `y`. By `exists_highCof_gt` there is such a `y ∈ W_n` in `V₀`. By (1) the same `y` has this property in `V`.
* `gen`: let `(f, pt)`, `y`, `Z`, `d`, `r` be as in this field. `y` has the property `HighCof L y` also in `V₀`. By (1), `Z ∈ V₀`, and the restriction of `r` to the pairs `(v, x)` with `v ⊆ Z ∪ {y}`, `|v| ≤ 2`, `x < d` belongs to `V₀`,
  because there are fewer than `λ` such pairs. Only these values of `r` matter. By `forces_isGen`, applied in `V₀`, the conditions `q` as in this field are dense.
* `step`: let `s ∈ Fr (n+1)`, and let `F` in `V` be a function from the finite subsets of `K` to the functions `L → L`. By (2) there is `c ∈ V₀` such that `c t a` is a name of `F t a`. Apply `ground_step` in `V₀` to `s` and `c`.
  It gives `s' ∈ Fr n`, `i`, and the clauses of the field up to `ForcesCaptures`. Let `Fd t a = c (f'[t]) a`, where `s' = (f', pt')`; this is a name of `F (f'[t]) a`. Finally let `y, t, a` be given. `ForcesCaptures` says: the conditions `q`
  for which there is `d` with

  > (4) for all `w` in the same position as `y` and all `q' ≤ q` that decide the bits below `d` of `w` and of `y` in the same way, there are `q'' ≤ q'` and `b` such that `q''` forces the value `b` for both names

  are dense. So there is such a `q ∈ g`, with some `d`. Now let `w` be in the same position as `y`, and let `q' ∈ g`, `q' ≤ q`, decide the bits in the same way. Every `q₁ ≤ q'` does the same. So by (4) the set of the conditions `q''` that force one value `b` for both names is dense below `q'`,
  and `g` contains one. This is what the field says.

**4.5. The theorem in `V`.** Now `theorem_V` can be applied in `V`:

```lean
theorem theorem_V (E : CohenExtension K L B) (hsc : Supercompact L) (hL : (#L).IsRegular) (hω : ℵ₀ < #L)
    (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    #K ≤ 2 ^ #L ∧ ∃ μ : Cardinal.{u}, ℵ₀ < μ ∧ μ < #L ∧ μ.ord.cof = ℵ₀ ∧ 2 ^ μ = Order.succ μ ∧
      ∃ C : CoherentSeq L (Order.succ μ).ord.ToType,
        ∀ (o : Colour) (c : Finset K → PName (C.Cnd ⊤) Colour) (p₀ : C.Cnd ⊤), ∃ p ≤ p₀, Forces (L := L) c o p
```

`Supercompact L` is the usual definition: for every `X` there is a normal, fine, `λ`-complete ultrafilter on the subsets of `X` of size `< λ`. `C` is a coherent sequence of normal ultrafilters with `o(λ) = χ = μ⁺`, and `C.Cnd ⊤` is Magidor's forcing for `C`
([`Coherent.lean`](lean/Erdos1167/Coherent.lean), [`Magidor.lean`](lean/Erdos1167/Magidor.lean)). `Forces c o p` ([`MainV.lean`](lean/Erdos1167/MainV.lean)) is a statement about the names `c t`, see 5.3.

## 5. From `V` to `W` [text]

**5.1. The model `W`.** In `V` take `μ`, `χ = μ⁺ = 2^μ` and `C` from 4.5. Let `P = C.Cnd ⊤`, let `G ⊆ P` be generic over `V`, and `W = V[G]`. Let `I = χ`.

**5.2. Cardinals that do not change.** Let `S ∈ V` have size at most `2^χ` in `V`, and let `f : χ → S` be in `W`. Then `f ∈ V`: let `c ∈ V` be as in (2). By `dense_decide` some `p ∈ G` satisfies: for every `i < χ` there is `s_i ∈ S` such that the conditions that force `s_i`
for `c i` are dense below `p`. By (3), `f(i) = s_i`; so `f` can be defined in `V` from `c` and `p`. Consequently, in `W` as in `V`: `ω < μ`, the cofinality of `μ` is `ω`, and `2^μ = μ⁺ = χ` (a surjection from a smaller cardinal, or a new subset of `μ`, would be a new function on a subset of `χ`). Also
`|K| ≤ 2^λ` holds in `W`, since `V` has an injection from `K` into the power set of `λ`.

**5.3. The structure `MagidorExtension K L I Colour P` exists in `W`.** (Definition: [`MagidorExt.lean`](lean/Erdos1167/MagidorExt.lean).) The fields:

* `dir`: `G` is a filter.
* `club`: let `pt ∈ V` be the relation from `exists_club`, and let `club a i` hold if `pt p a i` for some `p ∈ G`. The three properties of `club` follow from the four properties of `pt` in `exists_club`, by (3).
* `lim`: let `b ∈ L`. By `limit_cardinal` and (3) there are `p' ∈ G` and `d ∈ L` such that for every sequence `τ ∈ V` of names, indexed by the ordinals `j < b`, for ordinals `< d`: the conditions `r` for which there is `s < d` such that no `r' ≤ r` forces `s` for any `τ_j` are dense below `p'`.
  Suppose that `W` has a function `f` from `b` onto `d`. Let `τ` consist of names for its values, as in (2). Some `r ∈ G` is as described, with some `s`. Let `f(j) = s`, and let `q ∈ G` force `s` for `τ_j`. A common extension of `q` and `r` in `G` is a contradiction.
  So there is no such function, that is, `|b| < |d|` in `W`.
* `eval`: let `F` in `W` colour the finite subsets of `K`, and let `o` be a colour. Let `c ∈ V` be as in (2). By `theorem_V` the conditions `p` with `Forces c o p` are dense, so there is one in `G`. `Forces c o p` says that one of the following holds.
  * There are a colour `n ≠ o` and a set of four elements of `K` such that for each of its triples `t` the conditions that force `n` for `c t` are dense below `p`. By (3) one of them is in `G`.
  * There are `y ∈ K` and a function `H ∈ V` from `P` to the subsets of `K` such that: `H q ⊆ H r` for `r ≤ q`; all elements of `H q` are below `y`; for `q ≤ p` and every triple `t ⊆ H q ∪ {y}` the conditions that force `o` for `c t` are dense below `q`; and for every `b ∈ L`
    the conditions `r` with `|b| ≤ |H r|` (in `V`) are dense below `p`. By (3), if `q ∈ G` there is one of the former in `G`, and there is one of the latter in `G`; then `|b| ≤ |H r|` also in `W`.

  This is what the field says.

**5.4. Conclusion.** By 5.2 and 5.3 the theorem `MagidorExtension.not_statement` can be applied in `W`:

```lean
theorem MagidorExtension.not_statement (E : MagidorExtension K L I Γ P) (e : Γ ≃ Option (ULift.{u} ℕ)) [WellFoundedLT L] [WellFoundedLT I]
    (hK : #K ≤ 2 ^ #L) {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ)
    (hI : #I = Order.succ μ) (hIi : ∀ i : I, #(Iio i) < #I) : ¬ Statement.{u}
```

So `Statement` fails in `W`. ∎

## 6. What the Lean proof does (for orientation only)

* **Negative relation** ([`Pairs.lean`](lean/Erdos1167/Pairs.lean)). In `W`, `cf λ = χ = μ⁺ = 2^μ` and `cf μ = ω`. By Erdős–Hajnal–Rado there is `e : [χ]² → ω` without homogeneous triples in the colours `≥ 1` and without homogeneous sets of size `χ` in the colour `0`.
  Composing `e` with a map `λ → χ` with small fibres gives `λ ↛ (λ,(3)_ω)²`.
* **Positive relation** ([`Positive.lean`](lean/Erdos1167/Positive.lean), [`Levels.lean`](lean/Erdos1167/Levels.lean), [`Clusters.lean`](lean/Erdos1167/Clusters.lean)). Magidor's forcing decides the colour of a triple up to a small name, on a measure one set (pure decision, [`MagidorPure.lean`](lean/Erdos1167/MagidorPure.lean)).
  The Cohen subsets make the points of `2^λ` so interchangeable ([`Frames.lean`](lean/Erdos1167/Frames.lean), [`Typical.lean`](lean/Erdos1167/Typical.lean)) that every behaviour that occurs at a limit point occurs near it. If no set of four elements is homogeneous in a colour `≠ o`,
  then a homogeneous set in the colour `o` is built, which splits into `χ` clusters at one level of the generic club.
* **Large cardinals** ([`Supercompact.lean`](lean/Erdos1167/Supercompact.lean), [`Solovay.lean`](lean/Erdos1167/Solovay.lean)). Supercompact cardinals are strongly compact and carry coherent sequences of length `χ`; and there is `μ < λ` with `cf μ = ω` and `2^μ = μ⁺` (Solovay's theorem, and reflection).
* **Theorem B** ([`Cases.lean`](lean/Erdos1167/Cases.lean), [`Delta.lean`](lean/Erdos1167/Delta.lean), [`StepUpA.lean`](lean/Erdos1167/StepUpA.lean), [`StepUpB.lean`](lean/Erdos1167/StepUpB.lean), [`StepSimple.lean`](lean/Erdos1167/StepSimple.lean), [`SquareCase.lean`](lean/Erdos1167/SquareCase.lean)).
  The cases of EHMR84 cover everything under GCH, except `κ⁺ ↛ (κ,(4)_{cf τ})³` for singular `κ`, `τ` with `cf κ = τ⁺`. This last case follows from `□_κ` by walks on ordinals.

## 7. How to check it

See [`lean/README.md`](lean/README.md) for the commands, the list of files, and the list of the definitions that have to be read. In short:

```
cd lean
lake exe cache get
lake build
lake env lean Check.lean     # prints the statements and the axioms of the main theorems
```

## 8. What is new, and what is not

* **New:** Theorem A, its proof, and hence the independence. We found no earlier result of this kind for the relation of #1167; the search is described in [`RESEARCH.md`](RESEARCH.md) §2.
* **Not new:** the ingredients of Theorem B. Under GCH, Erdős, Hajnal and Rado settled in 1965 all relations except one type (EHMR84, p. 233 and Exception 3, p. 260). The remaining type was derived from square principles in DotCSV's manuscript about problem #1218
  (20 December 2026). Only the bookkeeping, and the formal proof here, are ours.
* **Antecedents of the method.** Dobrinen and Shelah (arXiv 2209.11226) add Cohen subsets and then a Prikry sequence to get the Halpern–Läuchli theorem for trees whose height is a singular cardinal of countable cofinality. That paper has no partition relation for triples.
* **Open:** whether `Statement` can fail under GCH; #1218 is the first case of this question, and it is not decided here (GCH fails in `W`).

## 9. Who checked what

The proofs, the Lean files and these texts were written by AI (Claude Opus 5.6, in Claude Code), and submitted by Juan Rusakiewicz. The Lean theorems are checked by the kernel of Lean 4. The steps marked [text] were read by independent AI referees; their reports are in
[`notes/`](notes/). No human expert has reviewed the work.
