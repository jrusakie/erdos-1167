# Erdős Problem #1167 is independent of ZFC (if supercompact cardinals are consistent)

This file is the proof. It has two kinds of steps:

* **[Lean]** a theorem that is proved in the Lean 4 project [`lean/`](lean/) of this repository, without `sorry` and with
  no axioms except the three standard ones (`propext`, `Classical.choice`, `Quot.sound`). All the combinatorics, and everything
  about Magidor's forcing, is of this kind.
* **[text]** a step from one model of set theory to the next. These steps are written out in full in sections 4 and 5
  (about three pages). They use only: the forcing theorem; a generic filter meets the dense sets of the ground model; a closed forcing adds no
  small sets; a small forcing preserves inaccessible cardinals, and it does not change larger strong limit cardinals and their successors; a consistent theory has a countable model; and these quoted theorems: Laver, Gödel, Jensen, the equivalence of the two usual definitions of supercompactness (normal ultrafilters; elementary embeddings), and the interpretation of Lean in ZFC with inaccessible cardinals.

[`counterexample.md`](counterexample.md) and [`positive.md`](positive.md) explain the same two proofs in the usual
mathematical style. They are not needed to check that #1167 is independent.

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

(What Lean gives literally, by the rule in section 3: in a model with infinitely many inaccessible cardinals, of which `θ₀` is the least that we use, if GCH and the squares hold below `θ₀`, then `Statement` holds for the sets of rank `< θ₀`. So, under the hypothesis of Theorem A, it holds in a model `L_{θ₀}` of ZFC + `V = L`. This is all that the independence needs.
The proof of Theorem B in ZFC alone, without inaccessible cardinals, is the ordinary proof in [`positive.md`](positive.md); it quotes some facts from EHMR84 and from Erdős–Hajnal–Rado 1965, which are theorems of ZFC.)

**Theorem A.** If the theory "ZFC + there is a supercompact cardinal" is consistent, then `Statement` can fail, already for `r = 2`: there is a model `W` of ZFC
with a singular limit cardinal `λ` such that

> `λ ↛ (λ, (3)_ω)²`  and  `2^λ → (λ, (4)_ω)³`

(one target `λ` and `ω` targets equal to `3`; note `λ+1 = λ` and `3+1 = 4`). So ZFC does not prove `Statement`.

## 3. What is proved in Lean, and how it is applied

### Theorem B is one Lean theorem

```lean
theorem statement_of_gch_of_square (hG : GCH.{u}) (hsq : ∀ κ : Cardinal.{u}, Singular κ → Square κ) : Statement.{u}
```

([`MainB.lean`](lean/Erdos1167/MainB.lean); the definitions `GCH`, `Singular`, `Square` are in [`Stepping.lean`](lean/Erdos1167/Stepping.lean).)
All facts from the book of Erdős, Hajnal, Máté and Rado (EHMR84) that are used, including the cases of their Lemma 24.1, are proved in Lean.
By theorems of Gödel and Jensen, the constructible universe `L` satisfies GCH and `□_κ` for all infinite cardinals `κ`. The Lean theorem is applied in the constructible universe of a model with inaccessible cardinals, to the sets of rank `< θ₀`; so it speaks about `L_{θ₀}`. See the end of this section.

### Theorem A is a chain of Lean theorems, each applied in its own model

`V₀ ⊆ V = V₀[g] ⊆ W = V[G]`: add many Cohen subsets of a sufficiently supercompact cardinal `λ`, and then make `λ` singular of cofinality `χ` by Magidor's forcing.

| Model | Lean theorem | What it says |
|---|---|---|
| `V₀` | [`Ground.lean`](lean/Erdos1167/Ground.lean): `directed_closed`, `frames_nonempty`, `exists_highCof_gt`, `ground_step`, `ground_rows`; [`Frames.lean`](lean/Erdos1167/Frames.lean): `forces_isGen` | certain sets of Cohen conditions are dense; every name for a function is "captured" after thinning out |
| `V` | [`TheoremA.lean`](lean/Erdos1167/TheoremA.lean): `theorem_V` | there are cardinals `μ` and `χ = μ⁺`, and a coherent sequence `C`, such that every condition of Magidor's forcing `C.Cnd ⊤` has an extension that forces: there is a homogeneous set as in `2^λ → (λ,(4)_ω)³` |
| `V` | [`MagidorPure.lean`](lean/Erdos1167/MagidorPure.lean): `dense_decide`; [`LastModel.lean`](lean/Erdos1167/LastModel.lean): `limit_cardinal`, `exists_club` | Magidor's forcing adds no functions from `χ` to sets of size at most `2^χ`; `λ` remains a limit cardinal; there is a generic unbounded set of type `χ` in `λ` (it is a club, but this is not used) |
| `W` | [`MagidorExt.lean`](lean/Erdos1167/MagidorExt.lean): `MagidorExtension.relations`, `MagidorExtension.not_statement` | the two relations of Theorem A hold, and `Statement` fails |

The two passages `V₀ → V` and `V → W` are stated as two Lean structures, `CohenExtension` and `MagidorExtension`. They are
lists of simple properties of a generic filter. Sections 4 and 5 check that they exist, field by field. As a control, [`Passages.lean`](lean/Erdos1167/Passages.lean) derives all fields in Lean from an explicit list of facts,
in which "belongs to the smaller model" is an abstract predicate: the facts (1), (2), (3) below, the theorems in the table, "sets that are defined in the smaller model belong to it", and "the smaller model is contained in the larger one".

### How a theorem of Lean is applied to a model

Let `θ₀ < θ₁ < …` be inaccessible cardinals. If `Type n` is interpreted as `V_{θ_n}`, then all theorems of Lean that use only the three standard axioms are true. (This is proved
in Carneiro, *The type theory of Lean*, 2019, for Lean 3. Lean 4 has two more rules, η for structures and nested inductive types. They hold in the same interpretation, but that proof does not treat them;
see the introduction of Carneiro, *Lean4Lean*, arXiv 2403.14064. The only nested inductive type on which our theorems depend is `Lean.Syntax`, a type of finite trees; see [`Dependencies.lean`](lean/Dependencies.lean).) So a theorem about `Type 0` is true for all sets of rank `< θ₀`.

In a model `M` with such cardinals we apply the theorems of Lean to the sets of rank `< θ₀`, and we do not mention this again. In particular a "function" or "set" of Lean is a function or a set *of the model `M`*.
The three models `V₀`, `V`, `W` have such cardinals, see 4.1; the only hypothesis is

> **(SC)** "ZFC + there is a supercompact cardinal" is consistent.

For Theorem B, (SC) gives a model `M` of ZFC with infinitely many inaccessible cardinals `θ_n` (a supercompact cardinal is a limit of inaccessible cardinals). They are inaccessible in `L^M`, so `Statement` is true for the sets of rank `< θ₀` of `L^M`. That is, `Statement` holds in the model `L_{θ₀}` of ZFC + `V = L`.

(The inaccessible cardinals are needed only for this literal use of Lean. The proofs in [`counterexample.md`](counterexample.md) and [`positive.md`](positive.md) are ordinary proofs in ZFC.)

## 4. From `V₀` to `V` [text]

**4.1. The model `V₀` and the cardinal `λ`.** By Laver (Israel J. Math. 29, 1978) and (SC) there is a countable model `V₀` of ZFC with a cardinal `Ω` that is supercompact, and that remains supercompact after every
`Ω`-directed closed forcing. (`V₀` need not be well-founded. All arguments take place inside `V₀`, `V` and `W`; countability is used only for the existence of generic filters.) We work in `V₀`. For a cardinal `λ` let `ν₀ = 2^{2^λ}`, let `ν_{n+1}` be the five times iterated exponential of `ν_n`, and let `W_n` be the ordinal `(ν_n)⁺` (`n < ω`). Let `K = B = W_3`, and `P_λ = Cond B λ` (see 4.2).
Let `φ(λ)` say: `λ` is regular, uncountable and a strong limit, and `P_λ` forces that `λ` is `ℶ_ω(λ)⁺`-supercompact. (That is: for every `X` of size at most `ℶ_ω(λ)⁺` there is a normal, fine, `λ`-complete ultrafilter on the set of the subsets of `X` of size `< λ`.)

> (0) There is `λ < Ω` with `φ(λ)`.

*Proof.* `φ(Ω)` is true, since `P_Ω` is `Ω`-directed closed: the union of a directed set of fewer than `Ω` conditions is a function, and its domain has size `< Ω`, because `Ω` is regular.
All quantifiers in `φ(λ)` can be restricted to `V_η`, where `η = ℶ_{ω+ω}(λ)`. Indeed, `|P_λ| < ℶ_ω(λ)`, so `ℶ_ω(λ)` and its successor are the same in the extension by `P_λ`. It is enough to consider `X = ℶ_ω(λ)⁺`, and nice names for the ultrafilters on the set of the subsets of `X` of size `< λ`. The ordinals `W_n`, `P_λ` and these names are in `V_η`,
and the forcing relation for the statement about them is definable in `V_η`. So `φ(Ω)` is also true in every transitive model of ZFC that contains `V_η` for `η = ℶ_{ω+ω}(Ω)`.
Since `Ω` is supercompact, there is an elementary embedding `j : V₀ → M` with critical point `Ω`, `j(Ω) > Ω` and `V_η ⊆ M`. In `M` there is a cardinal `λ < j(Ω)` with `φ(λ)`, namely `Ω`. So there is one below `Ω` in `V₀`. ∎

We fix such a `λ`, and `L = λ`. Let `row : K × L → B` be injective. `Ω` is a limit of inaccessible cardinals. Let `θ₀ < θ₁ < …` be inaccessible cardinals between `|P_λ|` and `Ω`. A forcing notion of size `< θ₀` does not destroy them. So they are inaccessible in `V₀`, in `V`, and in `W`
(in `V`, Magidor's forcing for `λ` has size at most `2^λ < θ₀`; Lean: `mk_cnd_top_le` in [`LastModel.lean`](lean/Erdos1167/LastModel.lean)).

**4.2. The forcing.** `Cond B λ` is the set of all partial functions from `B` to `{0,1}` with a domain of size `< λ`, ordered by extension. It is `λ`-directed closed (`directed_closed`). Let `g ⊆ Cond B λ` be generic over
`V₀`, and `V = V₀[g]`. Since the forcing is `< λ`-closed:

> (1) every function in `V` from a set of size `< λ` in `V₀` to a set in `V₀` belongs to `V₀`.

So a subset of size `< λ` in `V` of a set in `V₀` belongs to `V₀`. In `V`, `λ` is regular, uncountable and a strong limit by (1), and `ℶ_ω(λ)⁺`-supercompact by `φ(λ)`.

*A detail of the Lean definition.* In Lean a condition is a pair `(dom, val)` with a total function `val` on `B`, and only the values of `val` on `dom` matter. So `Cond B λ`, computed in `V`, has more elements than in `V₀`. But by (1) every condition `p` of `V` is equivalent to a
condition `p₀ ∈ V₀`, that is, `p ≤ p₀ ≤ p`. We say that `g` contains `p` if it contains `p₀`. A name `τ ∈ V₀` (see 4.3) becomes a name in `V`: let `p ⊩ s` if `p₀ ⊩ s` for some `p₀ ∈ V₀` equivalent to `p`. A statement about conditions in `g` does not change if a condition is replaced by an equivalent one. So we do not distinguish `p` and `p₀`.

**4.3. Names.** For a preorder `P` and a set `S`, a `PName P S` is a relation `p ⊩ s` between elements of `P` and of `S` that is monotone (`q ≤ p ⊩ s` implies `q ⊩ s`), functional (`p ⊩ s` and `p ⊩ s'` imply `s = s'`),
and dense (every `p` has some `q ≤ p` and `s` with `q ⊩ s`). (`τ.forces p s` in Lean. `τ.Val p s` says that no `q ≤ p` forces a value other than `s`. Since names are dense, the conditions that force `s` are then dense below `p`.) We use the following in both extensions. Let `P` be in a model `M`, `G ⊆ P` generic over `M`, `X, S ∈ M` and `f : X → S` in `M[G]`.

> (2) There is a function `c ∈ M` from `X` to `PName P S` such that for every `t ∈ X` some `q ∈ G` satisfies `(c t).forces q (f t)`.

*Proof.* Let `ḟ` be a name of `f`, and let `p₀ ∈ G` force `ḟ : X → S`. Fix `s₀ ∈ S` (if `S` is empty, so is `X`). Let `(c t).forces q s` if either `q ≤ p₀` and `q` forces `ḟ(t) = s`, or `q` is incompatible with `p₀` and `s = s₀`. ∎

> (3) If `D ∈ M` is dense below some `p ∈ G`, then for every `p' ∈ G` there is `q ∈ G ∩ D` with `q ≤ p'`.

*Proof.* Let `r ∈ G`, `r ≤ p, p'`. The conditions that are in `D` and below `r`, or incompatible with `r`, are dense. ∎

**4.4. The structure `CohenExtension K L B` exists in `V`.** (Definition: [`CohenExt.lean`](lean/Erdos1167/CohenExt.lean); check in Lean: `Passages.exists_cohenExtension`.) A *frame* on a linear order `Y` is a function `pt` that assigns an element `pt v x` of `B` to each finite `v ⊆ Y` and `x < λ`,
and that is injective on the pairs `(v, x)` with `|v| ≤ 3`. For `y ∈ Y` and `Z ⊆ Y ∖ {y}`, `w ∈ Y` is *in the same position* as `y` if `w ∉ Z`, and `z < w` if and only if `z < y`, for all `z ∈ Z`. The *bits below `d`* of `w` are the values of a condition at `pt (v ∪ {w}) x` for `v ⊆ Z`, `x < d`. Let `Fr n` be the set of all pairs `(f, pt) ∈ V₀` such that `f : W_n → K` is strictly increasing and `pt` is a frame on `W_n`,
that is, the set `frames K L B (W n)` *of the model `V₀`*. Let `G = g`. The fields:

* `dir`: `g` is a filter.
* `small`: let `S ⊆ B` in `V`, `|S| < λ`. Then `S ∈ V₀`. The conditions whose domain contains `S` are dense.
* `row_ne`: by `ground_rows` the conditions as in this field are dense, for given `y ≠ y'`.
* `nonempty`: `frames_nonempty`, applied in `V₀`.
* `lim`: `HighCof L y` says that every set of fewer than `λ` elements below `y` is bounded below `y`. By `exists_highCof_gt` there is such a `y ∈ W_n` in `V₀`. By (1) the small subsets of `W_n` are the same in `V₀` and `V`, so `HighCof L y` holds in `V₀` if and only if it holds in `V`. (This is used also in `gen` and `step`.)
* `gen`: let `(f, pt)`, `y`, `Z`, `d`, `r` be as in this field. Then `Z ∈ V₀`, and the restriction of `r` to the pairs `(v, x)` with `v ⊆ Z ∪ {y}`, `|v| ≤ 2`, `x < d` belongs to `V₀`,
  because there are fewer than `λ` such pairs. Only these values of `r` matter. By `forces_isGen`, applied in `V₀`, the conditions `q` as in this field are dense.
* `step`: let `s ∈ Fr (n+1)`, and let `F` in `V` be a function from the finite subsets of `K` to the functions `L → L`. By (2) there is `c ∈ V₀` such that `c t a` is a name of `F t a`. Apply `ground_step` in `V₀` to `s` and `c`.
  It gives `s' ∈ Fr n`, `i`, and the clauses of the field up to `ForcesCaptures`. Let `Fd t a = c (f'[t]) a`, where `s' = (f', pt')`; this is a name of `F (f'[t]) a`. Finally let `y`, `a` and `t` be given, with `y ∉ t` and `|t| ≤ 2`; "in the same position as `y`" and "bits" refer to `Z = t`. `ForcesCaptures` says: the conditions `q`
  for which there is `d` with

  > (4) for all `w` in the same position as `y` and all `q' ≤ q` that decide the bits below `d` of `w` and of `y` in the same way, there are `q'' ≤ q'` and `b` such that `q''` forces the value `b` for both names `Fd (t ∪ {w}) a` and `Fd (t ∪ {y}) a`

  are dense. So there is such a `q ∈ g`, with some `d`. Now let `w` be in the same position as `y`, and let `q' ∈ g`, `q' ≤ q`, decide the bits in the same way. Every `q₁ ≤ q'` does the same. So by (4) the set of the conditions `q''` that force one value `b` for both names is dense below `q'`,
  and `g` contains one. This is what the field says.

**4.5. The theorem in `V`.** Now `theorem_V` can be applied in `V` (`K` and `L` are ordinals, hence well-ordered; `L = λ` is a cardinal in `V`, so all its initial segments are smaller; the other hypotheses are in 4.2):

```lean
theorem theorem_V (E : CohenExtension K L B) (hsc : SupercompactUpTo (Order.succ (bethOmega #L)) L) (hL : (#L).IsRegular) (hω : ℵ₀ < #L)
    (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    #K ≤ 2 ^ #L ∧ ∃ μ : Cardinal.{u}, ℵ₀ < μ ∧ μ < #L ∧ μ.ord.cof = ℵ₀ ∧ 2 ^ μ = Order.succ μ ∧
      ∃ C : CoherentSeq L (Order.succ μ).ord.ToType,
        ∀ (o : Colour) (c : Finset K → PName (C.Cnd ⊤) Colour) (p₀ : C.Cnd ⊤), ∃ p ≤ p₀, Forces (L := L) c o p
```

The hypothesis `hsc` says that `λ` is `ℶ_ω(λ)⁺`-supercompact, as in `φ(λ)`. `C` is a coherent sequence of normal ultrafilters with `o(λ) = χ = μ⁺`, and `C.Cnd ⊤` is Magidor's forcing for `C`
([`Coherent.lean`](lean/Erdos1167/Coherent.lean), [`Magidor.lean`](lean/Erdos1167/Magidor.lean)). `Forces c o p` ([`MainV.lean`](lean/Erdos1167/MainV.lean)) is a statement about the names `c t`, see 5.3.

## 5. From `V` to `W` [text]

**5.1. The model `W`.** In `V` take `μ`, `χ = μ⁺ = 2^μ` and `C` from 4.5. Let `P = C.Cnd ⊤`. It is not empty, since `(∅, λ)` is a condition (`nonempty_cnd`). Let `G ⊆ P` be generic over `V`, and `W = V[G]`. Let `I = χ`.

**5.2. Cardinals that do not change.** Let `S ∈ V` have size at most `2^χ` in `V`, and let `f : χ → S` be in `W`. Then `f ∈ V`: let `c ∈ V` be as in (2). By `dense_decide` some `p ∈ G` satisfies: for every `i < χ` there is `s_i ∈ S` such that the conditions that force `s_i`
for `c i` are dense below `p`. By (3), `f(i) = s_i`; so `f` can be defined in `V` from `c` and `p`. Consequently, in `W` as in `V`: `ω < μ`, the cofinality of `μ` is `ω`, and `2^μ = μ⁺ = χ` (a surjection from a smaller cardinal, or a new subset of `μ`, would be a new function on a subset of `χ`). Also
`|K| ≤ 2^λ` holds in `W`, since `V` has an injection from `K` into the power set of `λ`.

**5.3. The structure `MagidorExtension K L I Colour P` exists in `W`.** (Definition: [`MagidorExt.lean`](lean/Erdos1167/MagidorExt.lean); check in Lean: `Passages.exists_magidorExtension`.) The fields:

* `dir`: `G` is a filter.
* `club`: let `pt ∈ V` be the relation from `exists_club`, and let `club a i` hold if `pt p a i` for some `p ∈ G`. The three properties of `club` follow from the four properties of `pt` in `exists_club`, by (3).
* `lim`: let `b ∈ L`. By `limit_cardinal` and (3) there are `p' ∈ G` and `d ∈ L` such that `|b| < |d|` in `V`, and for every sequence `τ ∈ V` of names, indexed by the ordinals `j < b`, for ordinals `< d`: the conditions `r` for which there is `s < d` such that no `r' ≤ r` forces `s` for any `τ_j` are dense below `p'`.
  Suppose that `|d| ≤ |b|` in `W`. Since `d ≠ 0`, there is in `W` a function `f` from `b` onto `d`. Let `τ` consist of names for its values, as in (2). Some `r ∈ G` is as described, with some `s`. Let `f(j) = s`, and let `q ∈ G` force `s` for `τ_j`. A common extension of `q` and `r` in `G` is a contradiction.
  So `|b| < |d|` in `W`.
* `eval`: let `F` in `W` colour the finite subsets of `K`, and let `o` be a colour. Let `c ∈ V` be as in (2). By `theorem_V` the conditions `p` with `Forces c o p` are dense, so there is one in `G`. `Forces c o p` says that one of the following holds.
  * There are a colour `n ≠ o` and a set of four elements of `K` such that for each of its triples `t` the conditions that force `n` for `c t` are dense below `p`. By (3) one of them is in `G`.
  * There are `y ∈ K` and a function `H ∈ V` from `P` to the subsets of `K` such that: `H q ⊆ H r` for `r ≤ q`; all elements of `H q` are below `y`; for `q ≤ p` and every triple `t ⊆ H q ∪ {y}` the conditions that force `o` for `c t` are dense below `q`; and for every `b ∈ L`
    the conditions `r` with `|b| ≤ |H r|` (in `V`) are dense below `p`. By (3), if `q ∈ G` and `q ≤ p` there is one of the former in `G`, and there is one of the latter in `G`; then `|b| ≤ |H r|` also in `W`.

  This is what the field says.

**5.4. Conclusion.** By 5.2 and 5.3 the theorem `MagidorExtension.not_statement` can be applied in `W`, with `Γ = Colour = Option (ULift ℕ)`, `e` the identity, and `I = χ = μ⁺`:

```lean
theorem MagidorExtension.not_statement (E : MagidorExtension K L I Γ P) (e : Γ ≃ Option (ULift.{u} ℕ)) [WellFoundedLT L] [WellFoundedLT I]
    (hK : #K ≤ 2 ^ #L) {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ)
    (hI : #I = Order.succ μ) (hIi : ∀ i : I, #(Iio i) < #I) : ¬ Statement.{u}
```

So `Statement` fails in `W`. More precisely, it fails for the sets of rank `< θ₀`; since `θ₀` is a strong limit above `2^λ`, the counterexample is the same there and in `W`. By the theorem `MagidorExtension.relations`, which has the same hypotheses,
in `W` the cardinal `λ` is a singular limit cardinal, `λ ↛ (λ,(3)_ω)²`, and `2^λ → (λ,(4)_ω)³`. ∎

## 6. What the Lean proof does (for orientation only)

* **Negative relation** ([`Pairs.lean`](lean/Erdos1167/Pairs.lean)). In `W`, `cf λ = χ = μ⁺ = 2^μ` and `cf μ = ω`. By Erdős–Hajnal–Rado there is `e : [χ]² → ω` without homogeneous triples in the colours `≥ 1` and without homogeneous sets of size `χ` in the colour `0`.
  Composing `e` with a map `λ → χ` with small fibres gives `λ ↛ (λ,(3)_ω)²`.
* **Positive relation** ([`Positive.lean`](lean/Erdos1167/Positive.lean), [`Levels.lean`](lean/Erdos1167/Levels.lean), [`Clusters.lean`](lean/Erdos1167/Clusters.lean)). Magidor's forcing decides the colour of a triple up to a small name, on a measure one set (pure decision, [`MagidorPure.lean`](lean/Erdos1167/MagidorPure.lean)).
  The Cohen subsets make the points of `2^λ` so interchangeable ([`Frames.lean`](lean/Erdos1167/Frames.lean), [`Typical.lean`](lean/Erdos1167/Typical.lean)) that every behaviour that occurs at a limit point occurs near it. If no set of four elements is homogeneous in a colour `≠ o`,
  then a homogeneous set in the colour `o` is built, which splits into `χ` clusters at one level of the generic club.
* **Large cardinals** ([`Supercompact.lean`](lean/Erdos1167/Supercompact.lean), [`Solovay.lean`](lean/Erdos1167/Solovay.lean)). Sufficiently supercompact cardinals are strongly compact for filters on `K`, and carry coherent sequences of length `χ`; and there is `μ < λ` with `cf μ = ω` and `2^μ = μ⁺` (Solovay's theorem, and reflection).
* **Theorem B** ([`Cases.lean`](lean/Erdos1167/Cases.lean), [`Delta.lean`](lean/Erdos1167/Delta.lean), [`StepUpA.lean`](lean/Erdos1167/StepUpA.lean), [`StepUpB.lean`](lean/Erdos1167/StepUpB.lean), [`StepSimple.lean`](lean/Erdos1167/StepSimple.lean), [`SquareCase.lean`](lean/Erdos1167/SquareCase.lean)).
  The cases of EHMR84 cover everything under GCH, except `κ⁺ ↛ (κ,(4)_{cf τ})³` for singular `κ`, `τ` with `cf κ = τ⁺`. This last case follows from `□_κ` by walks on ordinals.

## 7. How to check it

See [`lean/README.md`](lean/README.md) for the commands, the list of files, and the list of the definitions that have to be read. In short:

```
cd lean
lake exe cache get
lake build
lake env lean Check.lean     # checks the restated main theorems and prints their axioms
```

## 8. What is new, and what is not

* **New:** Theorem A, its proof, and hence the independence. We found no earlier result of this kind for the relation of #1167; the search is described in [`RESEARCH.md`](RESEARCH.md) §2.
* **Not new:** the ingredients of Theorem B. Under GCH, Erdős, Hajnal and Rado settled in 1965 all relations except one type (EHMR84, p. 233 and Exception 3, p. 260). The remaining type was derived from square principles in DotCSV's manuscript about problem #1218
  (20 December 2026). Only the bookkeeping, and the formal proof here, are ours.
* **Antecedents of the method.** Dobrinen and Shelah (arXiv 2209.11226) add Cohen subsets and then a Prikry sequence to get the Halpern–Läuchli theorem for trees whose height is a singular cardinal of countable cofinality. That paper has no partition relation for triples.
* **Open:** whether `Statement` can fail under GCH; #1218 is the first case of this question, and it is not decided here. GCH fails in `W`: both forcings have the `λ⁺`-chain condition, so `λ⁺ < |K| ≤ 2^λ` in `W`.

## 9. Who checked what

The proofs, the Lean files and these texts were written by AI (Claude Opus 5.6, in Claude Code), and submitted by Juan Rusakiewicz Serna. The Lean theorems are checked by the kernel of Lean 4. The steps marked [text] were read by independent AI referees:
[review 8](notes/review8.md) (section 4), [review 9](notes/review9.md) (section 5), [review 10](notes/review10.md) (the Lean definitions) and [review 11](notes/review11.md) (hypotheses, citations, claims). They refer to commit `32dc538`. They found one real gap: the theorem `limit_cardinal`
said less than the text used. It is repaired, and so are their smaller points. Two new referees then read the repaired version (commit `640fde2`): [review 12](notes/review12.md) (section 3, the choice of `λ`, the models in which Lean is applied) and [review 13](notes/review13.md) (each statement of Lean against the text).
They found no false step; their points of wording are corrected. Another referee read the passages that were changed after that, and found only points of wording. [`notes/response8-13.md`](notes/response8-13.md) lists what was changed. Reviews 1–7 are about the older proofs in `counterexample.md` and `positive.md`. No human expert has reviewed the work.
