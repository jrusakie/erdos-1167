# The negative stepping-up lemma for pairs can fail

**Erdős problem #1167, the case r = 2.** This file contains one theorem and its proof.

**The main steps are formally verified.** [`proof.md`](proof.md) gives the version of this proof in which every step, except the choice of the first model and the two passages
from a model to a generic extension, is a theorem of the Lean project [`lean/`](lean/). The present file is the same proof in the usual style (with slightly
different parameters, and with the order type `λ+1` in place of the cardinal `λ`). It is an explanation, and it is not needed to check the result.

Labels: **[proved]** means proved here in full; **[cited]** means quoted from the literature, with the source;
**[remark]** marks comments on which nothing depends.

## 0. Statement

`κ → (κ_α)^r_{α<γ}` means: for every colouring `c : [κ]^r → γ` there are `α < γ` and a set `H ⊆ κ` of size `κ_α`
(of order type `κ_α`, if `κ_α` is given as an ordinal) such that `c` is constantly `α` on `[H]^r`.
`(κ_0, (k)_ω)` stands for one target `κ_0` followed by `ω` targets equal to `k`.

Problem #1167 asks whether, for all finite `r ≥ 2`, all infinite `λ` and all cardinals `κ_α` (`α < γ`),

> (NSU)  `2^λ → (κ_α + 1)^{r+1}_{α<γ}` implies `λ → (κ_α)^r_{α<γ}`.

**Theorem 1 [proved, from the cited facts of §1].** Let `λ` be a supercompact cardinal. There is a forcing extension `W`
in which `λ` is a strong limit singular cardinal of uncountable cofinality and

* (a) `λ ↛ (λ, (3)_ω)²`;
* (b) `2^λ → (λ+1, (4)_ω)³`, where `λ+1` is an order type.

**Corollary 2 [proved].** In `W`, (NSU) fails for `r = 2`, `γ = ω`, `κ_0 = λ`, `κ_n = 3` for `1 ≤ n < ω`. It does not matter whether
`κ_α + 1` is read as a cardinal sum (then `λ+1 = λ` and `3+1 = 4`) or as an ordinal (then `λ+1` is an order type). Here `γ ≥ 2` and
every `κ_α > r`, so no degenerate parameters are involved.
Hence, if "ZFC + there is a supercompact cardinal" is consistent, then ZFC does not prove (NSU) for `r = 2`.

**A question in EHMR84.** Corollary 25.7 of [EHMR84] says that `2^κ ↛ (κ,(4)_ρ)³` if `2^ρ ≥ cf κ`. After it the authors write (p. 144): *"We do not know whether the condition 2^ρ ≥ cf(κ), which is
equivalent to cf(κ) ↛ (3)²_ρ […], can be replaced by the weaker condition cf(κ) ↛ (cf(κ),(3)_ρ)² if κ is singular."* In `W` this is not the case for `κ = λ` and `ρ = ω`, by Theorem 1(b) and (2.1) below. So, under the same
consistency assumption, ZFC does not prove that the condition can be replaced.

**What the theorem does not say.** It is a consistency result, relative to a large cardinal. It does not refute (NSU) in ZFC; in fact, if `V = L`, then (NSU) holds for all parameters with `γ ≥ 2` and all `κ_α > r` (`positive.md`).
In `W` the cardinal `2^λ` is much larger than `λ^+`, so GCH fails in `W`, and problem #1218, the instance of the same question
under GCH, is not touched.

**Idea.** `W` is obtained by first adding `κ = ℶ_{20}(λ)` Cohen subsets of `λ` and then making `λ` singular of cofinality `χ` with
Magidor's forcing. The value of a colouring at a triple is decided, up to a small piece of the generic object, by "pure" conditions,
and the Cohen subsets make the points of `κ` so interchangeable that every type which is realised is realised near every
limit point. A "level" calculus on `χ` then shows that, if no nonzero colour has a homogeneous 4-set, one can build a 0-homogeneous set
which first splits into `χ` branches at one level and then puts one cluster of points on each branch.

**The same question for square brackets [remark].** Problem 17 of the Erdős–Hajnal list (1971, p. 25) asks the question of #1167 for the relation `λ ↛ [κ_α]^r`. In 1974 Erdős and Hajnal
(*Unsolved and solved problems in set theory*, p. 274) wrote that *"A positive answer cannot be proved since e.g. assuming G.C.H. this would imply"* `ℵ_2 ↛ [ℵ_1]^3_{ℵ_1}` and hence a relation *"which is independent"*, and that
*"It seems likely that a very general form of the stepping up lemma is true in L"*. So the independence of the sister question was known. Their remark does not apply to the ordinary relation of #1167: for Problems 1–5, which are about it, they say on p. 269 that
the status *"did not change"*. Komjáth's survey of the list (*The Erdős–Hajnal problem list*, Bull. Symb. Logic 31 (2025), Problem 2) records for #1167 only the cases of EHMR84, Lemma 24.1.

**Antecedents of the method [remark].** Dobrinen and Shelah (*The Halpern–Läuchli theorem at singular cardinals and failures of weak versions*,
arXiv 2209.11226) add Cohen subsets and then a Prikry sequence to get the Halpern–Läuchli theorem for finitely many trees whose height is a singular
cardinal of countable cofinality. They build on earlier work of Shelah at a measurable cardinal. Their paper contains no partition relation for triples.

## 1. Facts used from the literature [cited]

* **(F1) Laver** (*Israel J. Math.* 29 (1978)). If `λ` is supercompact, there is a forcing extension `V_0` in which `λ` is supercompact
  and stays supercompact after every `λ`-directed closed forcing.
* **(F2) Solovay** (*Strongly compact cardinals and the GCH*, 1974). If `λ` is strongly compact and `ν > λ` is a singular strong limit
  cardinal, then `2^ν = ν^+`.
* **(F3)** If `λ` is supercompact (strong compactness is enough), every `λ`-complete filter on a set extends to a
  `λ`-complete ultrafilter on that set.
* **(F4) Erdős–Rado.** `ℶ_n(ν)^+ → (ν^+)^{n+1}_ν` for infinite `ν` and `n < ω`. (`ℶ_0(ν) = ν`, `ℶ_{n+1}(ν) = 2^{ℶ_n(ν)}`.)
* **(F5) Erdős–Hajnal–Rado** (EHMR84, Theorem 20.2, p. 110). If `μ` is singular and `2^μ = μ^+`, then `μ^+ ↛ (μ^+, (3)_{cf μ})²`.
* **(F6) Mitchell, Solovay, Magidor.** If `λ` is supercompact and `χ < λ` is regular and uncountable, there is a coherent sequence
  `U = ⟨U(α,i) : α ≤ λ, i < o(α)⟩` of normal ultrafilters (`U(α,i)` on `α`) with `o(λ) = χ` and `o(α) = 0` for all `α ≤ 2^χ`.
  *Proof, for the convenience of the reader.* (i) Every `𝒳 ⊆ P(λ)` belongs to `Ult(V,D)` for some normal ultrafilter `D` on `λ` (Solovay). Otherwise choose for each `α < λ` a counterexample `h(α) ⊆ P(α)` to the same
  statement for `α`, if there is one. Let `j : V → N` have critical point `λ` and `N` be closed under `2^λ`-sequences, and let `D = {Y ⊆ λ : λ ∈ j(Y)}`. Then `j(h)(λ)` is a counterexample for `λ` in `N`, hence in `V`; but `j(h)(λ)` is represented by `h` in `Ult(V,D)`, a contradiction.
  (ii) By (i) and recursion there are normal ultrafilters `U_i` on `λ`, `i < χ`, with `⟨U_i : i < j⟩ ∈ Ult(V,U_j)` for `j < χ`. Let `f^j_i` represent `U_i` in `Ult(V,U_j)`, `i < j`, and let `A_j ∈ U_j` be pairwise disjoint sets of ordinals `> 2^χ`.
  By recursion on `j` one can shrink `A_j` so that for all `α ∈ A_j` and `i < j`: `f^j_i(α)` is a normal ultrafilter on `α` which contains `A_i ∩ α`, and for all `i' < i` the function `β ↦ f^i_{i'}(β)` represents `f^j_{i'}(α)` in `Ult(V,f^j_i(α))`. Put `U(λ,i) = U_i`; `o(α) = j` and
  `U(α,i) = f^j_i(α)` for `α ∈ A_j`; and `o(α) = 0` for all other `α < λ`.
* **(F7) Magidor's forcing** `𝕄 = 𝕄[U]`, in the presentation of Benhamou–Gitik (arXiv 2009.12774, §1; also Magidor, *Fund. Math.* 99 (1978),
  and Gitik's chapter in the *Handbook of Set Theory*, §5). Put `𝓕_α = ⋂_{i<o(α)} U(α,i)` if `o(α) > 0`, and `𝓕 = 𝓕_λ`.
  A condition is a finite sequence `p = ⟨t_1,…,t_n,⟨λ,A⟩⟩`, where `t_k` is an ordinal `κ(t_k)` with `o(κ(t_k)) = 0`, or a pair
  `⟨κ(t_k), B(t_k)⟩` with `B(t_k) ∈ 𝓕_{κ(t_k)}`; `κ(t_1) < … < κ(t_n) < min A`; `min B(t_{k+1}) > κ(t_k)`; and `A ∈ 𝓕`.
  A stronger condition is obtained by shrinking the sets and by inserting new items taken from the sets (an item inserted before `t_{k+1}`
  has its ordinal in `B(t_{k+1})`, its order `o` is smaller than `o(κ(t_{k+1}))`, and its set is a subset of `B(t_{k+1})`). A *direct*
  extension only shrinks sets.
  We force below `⟨⟨λ, λ∖(2^χ+1)⟩⟩`, so all ordinals that occur are larger than `2^χ`. Let `G` be generic and let `C = C_G` be the set of all ordinals
  `κ(t_k)` of members of `G`. The facts that we use:
  1. *Prikry property*: every sentence of the forcing language is decided by a direct extension of any given condition.
  2. (a) If `p ∈ G`, then `κ(p) ⊆ C` and `C∖κ(p) ⊆ B(p)`, where `κ(p) = {κ(t_1),…,κ(t_n)}` and `B(p)` is the union of the sets in `p`.
     (b) If `q⌢⟨λ,A⟩ ∈ G`, `α` is the last ordinal of `q`, `B ∈ 𝓕` and `C∖(α+1) ⊆ B`, then `q⌢⟨λ,B∖(α+1)⟩ ∈ G`.
     *Proof of (b)* [proved]. If `β ∈ C∖(α+1)` and `o(β) > 0`, then `B∩β ∈ 𝓕_β`. Otherwise `β∖B ∈ U(β,i)` for some `i < o(β)`, and by coherence the conditions
     that contain an ordinal of `β∖B` between `α` and `β` are dense below a condition of `G` that contains `β`; so some element of `C∩(α,β)` is not in `B`, a contradiction. Now let
     `r ∈ G`; we may assume `r ≤ q⌢⟨λ,A⟩`, so `r = q'⌢⟨s_1,…,s_m⟩⌢⟨λ,A'⟩`, where `q'` is below `q` and has the last ordinal `α`. Intersect the sets of `s_1,…,s_m` and `A'` with `B`. The
     result is a condition below `r` and below `q⌢⟨λ,B∖(α+1)⟩`, because `κ(s_j) ∈ C∖(α+1) ⊆ B` and `o(κ(s_j)) < o(λ)`. So `q⌢⟨λ,B∖(α+1)⟩` is compatible with every
     member of `G`, hence it is in `G`.
  3. `C` is a club in `λ` of order type `ω^χ = χ`. We write `C = {c_v : v < χ}`, increasing. If `p = ⟨t_1,…,t_n,⟨λ,A⟩⟩` and `n ≥ 1`, then
     `p` decides the `b < χ` with `κ(t_n) = c_b`.
  4. `𝕄` satisfies the `λ^+`-chain condition (conditions with the same `⟨t_1,…,t_n⟩` are compatible), and adds no new subsets of `2^χ`
     (all the measures that occur are `(2^χ)^+`-complete, so the direct extension order is `(2^χ)^+`-closed).
  5. If `α = κ(t_k)` for some `k`, then `𝕄` below `p` is the product of the part up to `α` and the part above `α`; the part
     above `α` is again a forcing of the same kind, with all ordinals `> α`, and has the Prikry property.

## 2. The model

**2.1. `V_0` and `V`.** Let `V_0` be as in (F1). In `V_0` put `κ = ℶ_{20}(λ)`. Then `κ^λ = κ`. Let `P = Add(λ,κ)`: the set of all partial functions
`p : κ×λ → 2` with `|p| < λ`, ordered by reverse inclusion. Let `g ⊆ P` be generic over `V_0` and `V = V_0[g]`. We identify `g` with `⋃g`; so
for `p ∈ P`, `p ∈ g` means `p ⊆ g`.

`P` is `λ`-directed closed and has the `λ^+`-chain condition. So `V` and `V_0` have the same cardinals and cofinalities, the same `V_λ`, and the
same subsets of size `< λ` of `V_0`. In `V`, `λ` is supercompact and `2^λ = κ`.

**2.2. `μ` and `χ`.** In `V` there is an uncountable strong limit cardinal `μ < λ` with `cf μ = ω` and `2^μ = μ^+`. Indeed `ν = ℶ_ω(λ)` has these properties, by (F2).
Let `i : V → N` be elementary with critical point `λ`, `i(λ) > ν` and `N` closed under `2^ν`-sequences. In `N` there is a cardinal
below `i(λ)` with these properties, namely `ν`. By elementarity there is one below `λ` in `V`.
Fix `μ` and put `χ = μ^+ = 2^μ`. So `(2^ω)^+ < χ`, and by (F5)

> (2.1)  `χ ↛ (χ, (3)_ω)²`.

**2.3. `W`.** In `V` let `U` be as in (F6) for this `χ`, `𝕄` as in (F7), `G ⊆ 𝕄` generic over `V`, and `W = V[G]`.

**2.4. Tops and indices.** For `α < λ` let `𝕄_α` be the set of all finite sequences `q = ⟨t_1,…,t_n⟩`, `n ≥ 1`, that occur in a condition as the part below the
last item and have `κ(t_n) = α`. Let `Ω = {α < λ : 𝕄_α ≠ ∅}`; so `C ⊆ Ω`. Order `𝕄_α` by `q' ≤ q` iff `q'⌢⟨λ,A⟩ ≤ q⌢⟨λ,A⟩` for some (equivalently, every)
`A ∈ 𝓕` with `min A > α`. Clearly `|𝕄_α| ≤ 2^α < λ`. For `q ∈ 𝕄_α` and `A ∈ 𝓕` write

`q⌢A = q⌢⟨λ, A∖(α+1)⟩`.

The *top* of `q⌢A` is `α`, and its *index* is the `b` with `q⌢A ⊩ α = c_b` (F7.3). If `α ∈ C`, let `G_α = {q ∈ 𝕄_α : q⌢A ∈ G for some A}`. By (F7.5) it is
`𝕄_α`-generic over `V`.

* **(2.2)** If `q⌢A` has index `b` and `b < b' < χ`, some `q'⌢A ≤ q⌢A` has index `b'`.
  *Proof.* Let `G ∋ q⌢A` be generic and `β = c_{b'}`. Some `p ∈ G` below `q⌢A` contains `β` and forces `β = c_{b'}`. Write `p = q'⌢r⌢⟨λ,A'⟩` with
  `q' ∈ 𝕄_β`. Then `p ≤ q'⌢A ≤ q⌢A`. The condition `q'⌢A` decides the index of `β`, and by `p` the value is `b'`. ∎
* **(2.3)** If `q⌢A ∈ G` and the top of `q` is `α`, then `C∖(α+1) ⊆ A` (F7.2(a)).

**2.5. Lemma (pure decision) [proved from F7].** Let `S ∈ V`, `|S| < λ`, let `τ` be an `𝕄`-name with `⊩ τ ∈ S`, and let `α ∈ Ω`. There are an `𝕄_α`-name `τ_α` for an
element of `S`, `τ_α ⊆ S×𝕄_α`, and a set `B_α(τ) ∈ 𝓕` such that

> (2.4)  if `α ∈ C` and `C∖(α+1) ⊆ B_α(τ)`, then `τ[G] = τ_α[G_α]`.

*Proof.* Let `𝕄^{>α}` be the part above `α`, as in (F7.5). For `q ∈ 𝕄_α` and `s ∈ S` let `σ_{q,s}` be the sentence "`q ⊩_{𝕄_α} τ = s`" of the forcing language
of `𝕄^{>α}`; here `τ` is read as an `𝕄_α`-name in the extension by `𝕄^{>α}`. There are fewer than `λ` such sentences, and `𝓕` is `λ`-complete. So the Prikry property
of `𝕄^{>α}`, applied to conditions of the form `⟨⟨λ,A⟩⟩`, gives one `B ∈ 𝓕` such that `⟨⟨λ,B∖(α+1)⟩⟩` decides all `σ_{q,s}`. Let `T` be the set of all `(s,q)` for which it
decides `σ_{q,s}` positively. For every `q_0 ∈ 𝕄_α` there is `(s,q) ∈ T` with `q ≤ q_0`: in the extension by a generic for `𝕄^{>α}` containing `⟨⟨λ,B∖(α+1)⟩⟩`,
some `q ≤ q_0` decides `τ`, so some `σ_{q,s}` is true there. Hence `T` is an `𝕄_α`-name for an element of `S` (the `s` with `(s,q) ∈ T` for some `q` in the generic
filter; two such `s` cannot be different, because then a common extension of the two `q` would force two values), and `q_0⌢B ⊩ τ = T[Ġ_α]` for every `q_0 ∈ 𝕄_α`.
Put `τ_α = T`, `B_α(τ) = B`. If `α ∈ C` and `C∖(α+1) ⊆ B`, then `q⌢B ∈ G` for every `q ∈ G_α` by (F7.2(b)). ∎

We shall say "*`B` is safe above `α`*" if `α ∈ C` and `C∖(α+1) ⊆ B`.

**2.6. Lemma [proved from F7].** In `W`: `P(χ)^W = P(χ)^V`; `χ` is regular; `λ` is a strong limit cardinal with `cf λ = χ`; `2^λ = κ`; and `λ ↛ (λ,(3)_ω)²`.
In particular Theorem 1(a) holds.

*Proof.* The first two statements follow from (F7.4). `C` is cofinal in `λ` of type `χ`, so `cf λ = χ`. Let `ν < λ` and choose `α ∈ C`, `α > ν`. All measures that occur in `𝕄^{>α}` are
`(2^α)^+`-complete, so by the Prikry property `𝕄^{>α}` decides `2^α` many sentences by a direct extension. Hence every subset of `ν` in `W` is in `V[G_α]`, and `(2^ν)^W ≤ (2^{2^α})^V < λ`.
So `λ` is not collapsed (if `|λ|^W = ν < λ`, then `2^ν ≤ |λ| = ν`), and it is a strong limit. By the `λ^+`-chain condition `κ` stays a cardinal, and
`(2^λ)^W ≤ (|𝕄|^λ)^V ≤ κ^λ = κ`. (`|𝕄| ≤ 2^λ = κ`.)

Let `e : [χ]² → ω` witness (2.1) in `V`. As `P(χ)^W = P(χ)^V`, it witnesses (2.1) in `W`. For `x < λ` let `v(x) = min{v : x < c_v}`. Colour `{x,x'} ∈ [λ]²` with `e(v(x),v(x'))` if `v(x) ≠ v(x')`,
and with `0` otherwise. A 3-set homogeneous in a colour `n ≥ 1` has three different values of `v`, which form a 3-set homogeneous for `e` in colour `n`: impossible. If
`H ⊆ λ` is 0-homogeneous and `|H| = λ`, then `{v(x) : x ∈ H}` has size `χ`, because each class `{x : v(x) = v}` has size `< λ` and `cf λ = χ`; and it is 0-homogeneous for `e`: impossible. ∎

## 3. Frames: disjoint supports and genericity

Notation. For `p ∈ P` and `s ⊆ κ` let `p↾s = p↾(s×λ)`, and let `supp p` be the least `s` with `p = p↾s`; so `|supp p| < λ`. If `ρ : s → s'` is a bijection between
subsets of `κ` and `supp p ⊆ s`, let `ρ(p) = {((ρ(ξ),η),i) : ((ξ,η),i) ∈ p}`. `[X]^{≤3}` is the set of all subsets of `X` with at most 3 elements, *including* `∅`.
For `t ∈ [X]^{n}` we write `t = {t_1 < … < t_n}`.

**3.1. Definition (in `V_0`).** Let `X` be a set of ordinals. A *frame on `X`* is a triple `𝔛 = (X,S,π)` such that

* `S(u) ⊆ κ` and `|S(u)| ≤ λ` for `u ∈ [X]^{≤3}`, and `S(u) ∩ S(u') = ∅` for `u ≠ u'`;
* for `u,u' ∈ [X]^{≤3}` with `|u| = |u'|`, `π_{u,u'} : S(u) → S(u')` is a bijection; `π_{u,u} = id` and `π_{u',u''}∘π_{u,u'} = π_{u,u''}`.

For `T ⊆ X` let `S[T] = ⋃{S(u) : u ∈ [T]^{≤3}}`. If `e : T → T'` is an order isomorphism between subsets of `X`, let `ê = ⋃{π_{u,e[u]} : u ∈ [T]^{≤3}}`. This is a bijection
`S[T] → S[T']`. It is the identity on `S(u)` if `e` is the identity on `u` (in particular on `S(∅)`), and the map belonging to `e'∘e` is `ê'∘ê`.

A frame `𝔛* = (X*,S*,π*)` *extends* `𝔛` if `X* ⊆ X`, and `S(u) ⊆ S*(u)`, `π_{u,u'} ⊆ π*_{u,u'}` for all `u,u' ∈ [X*]^{≤3}` with `|u| = |u'|`. Then `ê ⊆ ê*` for every order isomorphism `e`
between subsets of `X*`; here `ê*` is computed in `𝔛*`. The *trivial* frame on `X` has `S(u) = ∅` for all `u`. The restriction of a frame on `X` to a subset of `X` is a frame.

**3.2. Definition.** Let `F ∈ V` be a function `[X]^{≤3}×λ → V_λ`. The frame `𝔛` *captures* `F` if `F = Ḟ[g]` for some `P`-name `Ḟ`, `⊩ Ḟ : [X]^{≤3}×λ → V_λ`, such that for all
`t,t' ∈ [X]^{≤3}` with `|t| = |t'|`, `e : t → t'` the order isomorphism, `p ∈ P`, `ξ < λ`, `a ∈ V_λ`:

* (C1) if `p ⊩ Ḟ(t,ξ) = a`, then `p↾S[t] ⊩ Ḟ(t,ξ) = a`;
* (C2) if `supp p ⊆ S[t]` and `p ⊩ Ḟ(t,ξ) = a`, then `ê(p) ⊩ Ḟ(t',ξ) = a`.

If `F` is defined on a larger set, "`𝔛` captures `F`" means that `𝔛` captures the restriction `F↾([X]^{≤3}×λ)`.

If `𝔛` captures `F` and `𝔛*` extends `𝔛`, then `𝔛*` captures `F`: (C1) is clear, and for (C2) apply (C1) and (C2) of `𝔛` to `p↾S[t]` and use `ê ⊆ ê*`.

**3.3. Lemma [proved from (F4)].** In `V_0` let `ν ≥ 2^λ` be a cardinal, and let `𝔛` be a frame on a set `X` whose order type is at least `ℶ_5(ν)^+`. Let `F ∈ V`,
`F : [X]^{≤3}×λ → V_λ`. Then some frame `𝔛*` on a set `X* ⊆ X` of order type `ν^+` extends `𝔛` and captures `F`.

*Proof.* We work in `V_0`. Fix a name `Ḟ` for `F` with `⊩ Ḟ : [X]^{≤3}×λ → V_λ`. (`V_λ` is the same in `V_0` and in `V`.)

*Step 1: supports.* For `t ∈ [X]^{≤3}` and `ξ < λ` let `𝒜_{t,ξ}` be a maximal antichain of conditions that decide `Ḟ(t,ξ)`; it has at most `λ` elements.
Let `D_t` be the union of `S[t]`, `{0}` and all `supp p`, `p ∈ 𝒜_{t,ξ}`, `ξ < λ`. So `0 < |D_t| ≤ λ`, and

> (3.1)  if `p ⊩ Ḟ(t,ξ) = a`, then `p↾D_t ⊩ Ḟ(t,ξ) = a`.

Otherwise some `p' ≤ p↾D_t` forces `Ḟ(t,ξ) ≠ a`. Take `r ∈ 𝒜_{t,ξ}` compatible with `p'`. It forces some value `a' ≠ a`. On `D_t` both `p` and `r` are contained in the function
`p' ∪ r`, and `supp r ⊆ D_t`; so `p ∪ r` is a condition, and it forces two different values: a contradiction.

For `n ≤ 3` fix `t^n ∈ [X]^n` and an enumeration of `S[t^n]` of length `λ_n ≤ λ`. Put `I_n = ({0}×λ_n) ∪ ({1}×λ)`. For `t ∈ [X]^n` let `x_t : I_n → D_t` be the surjection such that
`x_t(0,ζ)` is the image of the `ζ`-th element of `S[t^n]` under `ê`, where `e : t^n → t` is the order isomorphism, and `x_t(1,·)` is a fixed enumeration of `D_t` (with repetitions).
Then for `t,t' ∈ [X]^n` and the order isomorphism `e : t → t'`

> (3.2)  `x_{t'}(0,ζ) = ê(x_t(0,ζ))` for `ζ < λ_n`, and `{x_t(0,ζ) : ζ < λ_n} = S[t]`.

*Step 2: homogeneity.* For `t ∈ [X]^n`, `n ≤ 3`, let `N(t)` be the set of all triples `(ξ,a,p̄)` such that `p̄` is a function with `dom p̄ ⊆ I_n×λ`, `|p̄| < λ`, `ran p̄ ⊆ 2`, the relation
`x_t(p̄) = {((x_t(ι),η),i) : ((ι,η),i) ∈ p̄}` is a function (so it is a condition), and `x_t(p̄) ⊩ Ḟ(t,ξ) = a`. For `t,r ∈ [X]^{≤3}` let `E(t,r) = {(ι,ι') : x_t(ι) = x_r(ι')}`.
For `τ ∈ [X]^6` and `d ⊆ {1,…,6}` let `τ[d] = {τ_i : i ∈ d}`, and let `Θ(τ)` be the sequence of all `N(τ[d])` and `E(τ[d],τ[d'])`, where `d,d'` run over the subsets of `{1,…,6}` with at most 3 elements.
There are at most `2^λ ≤ ν` possibilities for `Θ(τ)`. By (F4) there is `X^h ⊆ X` of order type `ν^+` such that `Θ` is constant on `[X^h]^6`.

Say that two pairs `(t,r)` and `(t',r')` of elements of `[X^h]^{≤3}` *have the same pattern* if some order isomorphism `t∪r → t'∪r'` maps `t` to `t'` and `r` to `r'`. Every subset of `X^h` with
at most 6 elements is an initial segment of a 6-element subset of `X^h`. So, if `(t,r)` and `(t',r')` have the same pattern,

> (3.3)  `x_t(ι) = x_r(ι')` iff `x_{t'}(ι) = x_{r'}(ι')`;  and `N(t) = N(t')`.

Let `X*` be the set of those `x ∈ X^h` for which the order type of `X^h ∩ x` is a nonzero limit ordinal. Then `X*` has order type `ν^+`. Below each element of `X*`, between any two elements
of `X*`, and above each element of `X*` there are infinitely many elements of `X^h`; moreover, below `z ∈ X*` there are such elements above any given finite subset of `X^h ∩ z`. We refer to this as *room*.

*Step 3: essential coordinates.* Let `n ≤ 3` and `ι ∈ I_n`. Let `d(ι) = d_n(ι)` be the set of those `i ∈ {1,…,n}` such that `x_t(ι) ≠ x_{t'}(ι)` whenever `t,t' ∈ [X^h]^n` differ exactly in
their `i`-th elements. By (3.3), if this inequality holds for one such pair, it holds for all of them. For `t ∈ [X^h]^n` put `t[ι] = {t_i : i ∈ d(ι)}`.

*Claim A.* If `t,t' ∈ [X^h]^n` and `t[ι] = t'[ι]`, then `x_t(ι) = x_{t'}(ι)`.
Let `t''_i = max(t_i,t'_i)`. Then `t'' ∈ [X^h]^n`. One gets from `t` to `t''` by changing the `n`-th element, then the `(n−1)`-st, and so on, whenever the new value is different; all intermediate sequences are increasing, and
only elements with index outside `d(ι)` are changed. So `x_t(ι) = x_{t''}(ι)`, and in the same way `x_{t'}(ι) = x_{t''}(ι)`.

*Claim B.* If `t,r ∈ [X^h]^{≤3}` and `x_t(ι) = x_r(ι')`, then `t[ι] = r[ι']`.
By (3.3) we may replace `(t,r)` by a pair with the same pattern and assume `t ∪ r ⊆ X*`. Suppose, say, that `z = t_i ∈ t[ι]∖r[ι']`. If `z ∈ r`, then the index of `z` in `r` is
outside `d(ι')`. Replace `z` in `r` by an element of `X^h` which is smaller than `z` and larger than all elements of `t∪r` below `z` (room). By Claim A this does not change `x_r(ι')`. So we may assume `z ∉ r`. Choose
`z* ∈ X^h`, `z* < z`, larger than all elements of `t∪r` below `z` (room), and let `t*` be `t` with `z` replaced by `z*`. The pairs `(t,r)` and `(t*,r)` have the same pattern. So `x_{t*}(ι) = x_r(ι') = x_t(ι)`, although `t`
and `t*` differ exactly in the `i`-th element and `i ∈ d(ι)`: a contradiction. The case `r[ι'] ⊄ t[ι]` is symmetric.

*Step 4: the new frame.* For `u ∈ [X*]^{≤3}` let `S*(u)` be the set of all `x_t(ι)` with `t ∈ [X^h]^{n}`, `n ≤ 3`, `ι ∈ I_n`, `t[ι] = u`. By Claim A `|S*(u)| ≤ λ`, and by Claim B these sets are pairwise disjoint. For `|u| = |u'|` let

`π*_{u,u'}(x_t(ι)) = x_{t'}(ι)` whenever `t,t' ∈ [X^h]^n`, `t[ι] = u`, `t'[ι] = u'`.

*This is well defined, and a bijection.* By room there is `t ∈ [X^h]^n` with `t[ι] = u` iff `|d_n(ι)| = |u|`, and the same holds for `u'`. Let `x_t(ι) = x_r(ι')` and `t[ι] = r[ι'] = u`. By room there are `t',r'` such that `(t',r')`
has the same pattern as `(t,r)` and the isomorphism `t∪r → t'∪r'` maps `u` to `u'`. By (3.3) `x_{t'}(ι) = x_{r'}(ι')`, and by Claim A these two values depend only on `ι,u'` and on `ι',u'`. So `π*_{u,u'}` is well defined. Clearly
`π*_{u',u}` is its inverse, `π*_{u,u} = id` by Claim A, and the composition rule holds.

*`𝔛*` extends `𝔛`.* Let `t ∈ [X*]^n`, `u ⊆ t`, `x ∈ S(u)`. By (3.2) `x = x_t(0,ζ)` for some `ζ`. Let `i ∈ {1,…,n}`, let `t' ∈ [X^h]^n` differ from `t` exactly in the `i`-th element, and let `e : t → t'` be the order isomorphism. Then `x_{t'}(0,ζ) = ê(x) ∈ S(e[u])`.
If `t_i ∈ u`, then `e[u] ≠ u` and `x_{t'}(0,ζ) ≠ x`; if `t_i ∉ u`, then `e` is the identity on `u` and `x_{t'}(0,ζ) = x`. So `t[(0,ζ)] = u` and `x ∈ S*(u)`. Moreover, if `u' ∈ [X*]^{≤3}`, `|u'| = |u|`, take `t = u`, `t' = u'` here: `π*_{u,u'}(x) = x_{u'}(0,ζ) = π_{u,u'}(x)` by (3.2).

*`𝔛*` captures `F`.* Let `t,t' ∈ [X*]^n`, `e : t → t'` the order isomorphism. Every element of `D_t` is some `x_t(ι)`, and `t[ι] ⊆ t`; so `D_t ⊆ S*[t]`, and (C1) follows from (3.1). For (C2) let `supp p ⊆ S*[t]` and `p ⊩ Ḟ(t,ξ) = a`. By (3.1) we may assume `supp p ⊆ D_t`
(`ê*(p↾D_t) ⊆ ê*(p)`). Choose for each `x ∈ supp p` one `ι_x ∈ I_n` with `x_t(ι_x) = x`, and let `p̄ = {((ι_x,η),i) : ((x,η),i) ∈ p}`. Then `x_t(p̄) = p`, so `(ξ,a,p̄) ∈ N(t) = N(t')`. Hence `x_{t'}(p̄)` is a condition and forces `Ḟ(t',ξ) = a`. Finally
`ê*(x_t(ι)) = π*_{t[ι],t'[ι]}(x_t(ι)) = x_{t'}(ι)`, because `e` maps `t[ι]` to `t'[ι]`. So `x_{t'}(p̄) = ê*(p)`. ∎

**3.4. Lemma (genericity) [proved].** Let `𝔛` be a frame on `X`, `T ⊆ X`, `|T| < λ`, `Y ⊆ X∖T`, `Y ∈ V_0`, `|Y| ≥ λ`. Let `⟨r_w : w ∈ Y⟩ ∈ V_0` be a sequence of conditions with `supp r_w ⊆ ⋃{S(u) : w ∈ u ∈ [T∪{w}]^{≤3}}`. Then `r_w ∈ g` for some `w ∈ Y`.

*Proof.* The sets `supp r_w` are pairwise disjoint. If `p ∈ P`, then `|supp p| < λ`; so there is `w ∈ Y` with `supp p ∩ supp r_w = ∅`, and `p ∪ r_w` is a condition. So the set of all conditions that contain some `r_w` is dense, and it is in `V_0`. ∎

## 4. Limit points and converging ultrafilters

We work in `V`. Let `𝔛 = (X,S,π)` be a frame (so `𝔛 ∈ V_0`). Every `Z ⊆ X` with `|Z| < λ` is in `V_0` (2.1).

**4.1. Definition.** `y ∈ X` is a *limit point* of `𝔛` if the order type of `X ∩ y` has cofinality `≥ λ`. Let `y` be a limit point, `Z ⊆ X∖{y}`, `|Z| < λ`. Put

`X(y,Z) = {w ∈ X : w < y, and z < w for all z ∈ Z ∩ y}`.

This set is in `V_0`, is disjoint from `Z`, and has size `≥ λ`, because `Z ∩ y` is bounded in `X ∩ y`. For `w ∈ X(y,Z)` let `e_w : Z∪{y} → Z∪{w}` be the identity on `Z` and `e_w(y) = w`; this is an order isomorphism.
For `r ∈ g` with `supp r ⊆ S[Z∪{y}]` let `N(y;Z,r) = {w ∈ X(y,Z) : ê_w(r) ∈ g}`.

An ultrafilter `𝓤 ∈ V` on `X ∩ y` *converges to `y` in `𝔛`* if it is `λ`-complete and contains all the sets `N(y;Z,r)`.

**4.2. Lemma [proved].** Suppose `𝔛` captures `F`, `𝓤` converges to `y` in `𝔛`, `Z ⊆ X∖{y}`, `|Z| < λ`, and `δ < λ`. Then for `𝓤`-almost all `w`: `w ∈ X(y,Z)`, and `F(t∪{w},ξ) = F(t∪{y},ξ)` for all `t ∈ [Z]^{≤2}` and `ξ < δ`.

*Proof.* For `t ∈ [Z]^{≤2}` and `ξ < δ` choose `p_{t,ξ} ∈ g` which forces `Ḟ(t∪{y},ξ) = F(t∪{y},ξ)`; by (C1) we may take `supp p_{t,ξ} ⊆ S[t∪{y}]`. Let `r` be the union of these conditions. Then `r ∈ P` and `r ∈ g`. If `w ∈ N(y;Z,r)`, then `ê_w(p_{t,ξ}) ⊆ ê_w(r) ∈ g`, and
by (C2) `ê_w(p_{t,ξ})` forces `Ḟ(t∪{w},ξ) = F(t∪{y},ξ)`. ∎

**4.3. Limits.** Call `F : [X]^{≤3}×λ → V_λ` *small* if for every `ξ < λ` the set `{F(t,ξ) : t ∈ [X]^{≤3}}` has size `< λ`. If `F` is small, `𝓤` is a `λ`-complete ultrafilter on `X∩y` and `t` is finite, then the function
`w ↦ F(t∪{w},ξ)` is constant on a set in `𝓤`; we write `𝓤-lim_w F(t∪{w},ξ)` for the value.

**4.4. Lemma [proved from (F3)].** Let `y` be a limit point of `𝔛`.

(a) Some `𝓤` converges to `y` in `𝔛`.

(b) (*Transfer.*) Let `𝔛*` on `X*` extend `𝔛`. Suppose that `y` is also a limit point of `𝔛*`, that `𝔛` captures the small function `F`, and that `𝓤` converges to `y` in `𝔛`. Then there is an ultrafilter `𝓤*` on `X* ∩ y` which converges to `y` in `𝔛*` and satisfies

> (4.1)  `𝓤*-lim_w F(t∪{w,y},ξ) = 𝓤-lim_w F(t∪{w,y},ξ)` for all `ξ < λ` and all `t ⊆ X*∖{y}` with `|t| ≤ 1`.

*Proof.* (a) `N(y;Z,r)` is not empty: for `w ∈ X(y,Z)` the condition `ê_w(r)` is the union of `r↾S[Z] ∈ g` and of a condition `r_w` with `supp r_w ⊆ ⋃{S(u) : w ∈ u ∈ [Z∪{w}]^{≤3}}`. By Lemma 3.4 (with `T = Z`, `Y = X(y,Z)`), `r_w ∈ g` for some `w`.
Moreover `N(y;⋃Z_i,⋃r_i) ⊆ ⋂N(y;Z_i,r_i)` for fewer than `λ` pairs `(Z_i,r_i)`. So the sets `N(y;Z,r)` generate a `λ`-complete proper filter on `X ∩ y`. Use (F3).

(b) Let `ℓ(t,ξ)` be the right-hand side of (4.1). For `Z ⊆ X*∖{y}`, `|Z| < λ`, `δ < λ` and `r ∈ g` with `supp r ⊆ S*[Z∪{y}]` let `N*(Z,r,δ)` be the set of all `w ∈ X*(y,Z)` such that `ê*_w(r) ∈ g`, and `F(t∪{w,y},ξ) = ℓ(t,ξ)` for all `t ∈ [Z]^{≤1}` and `ξ < δ`. As in (a) it suffices to
show that these sets are not empty.

Let `r° = r↾S[Z∪{y}]`. Since `𝓤` converges to `y` in `𝔛`, there is `w° ∈ X(y,Z)` with `ê_{w°}(r°) ∈ g` and `F(t∪{w°,y},ξ) = ℓ(t,ξ)` for all `t ∈ [Z]^{≤1}`, `ξ < δ`. By (C1) there is `q ∈ g` with `supp q ⊆ S[Z∪{w°,y}]` which contains `ê_{w°}(r°)` and forces all the statements
`Ḟ(t∪{w°,y},ξ) = ℓ(t,ξ)`, `t ∈ [Z]^{≤1}`, `ξ < δ`.

Let `Y = X*(y,Z)`; then `Y ∈ V_0` and `|Y| ≥ λ`. For `w ∈ Y` let `f_w : Z∪{w°,y} → Z∪{w,y}` be the identity on `Z∪{y}` and `f_w(w°) = w`. It is an order isomorphism, since `w°` and `w` are both in `X(y,Z)`. Put `s_w = f̂_w(q) ∪ ê*_w(r)`.

*`s_w` is a function.* Let `((x,η),i) ∈ f̂_w(q)` and `((x,η),i') ∈ ê*_w(r)`. Then `x ∈ S(u)` for some `u ⊆ Z∪{w,y}`, and `x ∈ S*(u')` for some `u' ⊆ Z∪{w}`. As `S(u) ⊆ S*(u)`, and different sets `S*(·)` are disjoint, `u = u' ⊆ Z∪{w}`. So `x = ê_w(x_0)` for some `x_0 ∈ S[Z∪{y}]`. As
`ê_w ⊆ ê*_w` and `ê*_w` is one-to-one, `((x_0,η),i') ∈ r`, hence `∈ r°`. So `((ê_{w°}(x_0),η),i') ∈ ê_{w°}(r°) ⊆ q`. Since `f_w∘e_{w°} = e_w`, we get `f̂_w(ê_{w°}(x_0)) = ê_w(x_0) = x`, so `((x,η),i') ∈ f̂_w(q)`, and `i = i'`.

*Some `s_w` is in `g`.* The maps `f̂_w` and `ê*_w` are the identity on the sets `S*(u)` with `w ∉ u` that matter: if `u ⊆ Z∪{w,y}` and `w ∉ u`, then `f_w` is the identity on `u ⊆ Z∪{y}`; if `u ⊆ Z∪{w}` and `w ∉ u`, then `e_w` is the identity on `u ⊆ Z`. So the part of `s_w` on
`⋃{S*(u) : w ∉ u}` is contained in `q ∪ r ⊆ g`. Let `r_w` be the rest of `s_w`; then `supp r_w ⊆ ⋃{S*(u) : w ∈ u ∈ [Z∪{y}∪{w}]^{≤3}}`. By Lemma 3.4 for `𝔛*`, `T = Z∪{y}` and `Y`, there is `w ∈ Y` with `r_w ∈ g`. For this `w`, `s_w ⊆ g`.

So `ê*_w(r) ∈ g`, and `f̂_w(q) ∈ g`. By (C2) for `𝔛`, `f̂_w(q)` forces `Ḟ(t∪{w,y},ξ) = ℓ(t,ξ)` for `t ∈ [Z]^{≤1}`, `ξ < δ`. Hence `w ∈ N*(Z,r,δ)`. ∎

## 5. Levels

In `V` let `ċ` be an `𝕄`-name, `⊩ ċ : [κ]³ → ω`. We shall prove:

> (5.1)  If `p_0 ∈ 𝕄` forces that no 4-element set is homogeneous for `ċ` in a colour `≠ 0`, then some `p ≤ p_0` forces that there is a 0-homogeneous set of order type `λ+1`.

This gives Theorem 1(b), because `2^λ = κ` in `W`. Fix `ċ` and `p_0`. In `W` write `c = ċ[G]`; we write `c(x,x',x'')` for `c({x,x',x''})`, and similarly for the functions below; the order of the arguments does not matter for `c` and `h`.

Whenever `τ` is an `𝕄`-name for an element of a set `S ∈ V_λ` and `α ∈ Ω`, let `τ_α ⊆ S×𝕄_α` and `B_α(τ) ∈ 𝓕` be as in Lemma 2.5, chosen in `V` once and for all. For fixed `S` and `α` there are fewer than `λ` possibilities for `τ_α`.
Let `R = (ω^χ)^V`, the set of all functions `χ → ω` in `V`. By 2.6, `W` has no other functions `χ → ω`, and all functions `χ → R×R` in `W` are in `V`. The sets `R` and `(R×R)^χ` are in `V_λ`.

**5.1. Layer 0.** For `t ∈ [κ]³` and `α ∈ Ω` let `h_α(t) = (ċ(t))_α` and `B_α(t) = B_α(ċ(t))`. So

* (5.2) if `B_α(t)` is safe above `α`, then `c(t) = h_α(t)[G_α]`.

Let `F_0(t,α) = h_α(t)` if `|t| = 3` and `α ∈ Ω`, and `F_0(t,α) = ∅` for the other arguments; `F_0` is small. In `V_0` put `ν_2 = 2^λ`, `ν_1 = ℶ_5(ν_2)`, `ν_0 = ℶ_5(ν_1)`; so `ℶ_5(ν_0)^+ = ℶ_{16}(λ)^+ ≤ κ`. By Lemma 3.3, applied to the trivial frame on `κ`,
there is a frame `𝔛_0` on a set `X_0 ⊆ κ` of order type `ν_0^+` which captures `F_0`. Let `X_0'` be the set of limit points of `𝔛_0`. It has order type `ν_0^+` too, since it consists of the elements of `X_0` whose index in the increasing enumeration of `X_0` has cofinality `≥ λ`.

For `y ∈ X_0'` fix `𝓤^0_y` converging to `y` in `𝔛_0` (4.4(a)). For `z ∈ X_0∖{y}` and `α ∈ Ω` let

* (5.3) `ε^α_y(z) = 𝓤^0_y-lim_w h_α(z,w,y)`.

This is one of the names `h_α(z,w,y)`, so it is an `𝕄_α`-name for an element of `ω`. In `W` let `E(z;y) : χ → ω` be the function

* (5.4) `E(z;y)(v) = ε^α_y(z)[G_α]`, where `α = c_v`.

*(Meaning: `E(z;y)(v)` is the colour that `z` sees in a pair `{w,y}` when `w` is a typical point close to `y`, chosen at level `v`.)* Then `E(z;y) ∈ R`. Put `Ê_α(z;y) = (E(z;y))_α`, `B_α(z;y) = B_α(E(z;y))`. So

* (5.5) if `B_α(z;y)` is safe above `α`, then `E(z;y) = Ê_α(z;y)[G_α]`.

**5.2. Layer 1.** For `t ∈ [X_0']^{≤3}` and `α ∈ Ω` let `F_1({x,x'},α) = (Ê_α(x;x'),Ê_α(x';x))` if `x < x'`, `F_1(t,α) = h_α(t)` if `|t| = 3`, and let all other values of `F_1` be `∅`. By Lemma 3.3, applied to the restriction of `𝔛_0` to `X_0'`, there is a frame
`𝔛_1` on a set `X_1 ⊆ X_0'` of order type `ν_1^+` which extends `𝔛_0` and captures `F_1`. Let `X_1'` be the set of limit points of `𝔛_1`; its order type is `ν_1^+`. For `y ∈ X_1'` let `𝓤^1_y` be an ultrafilter that converges to `y` in `𝔛_1` and is obtained from `𝓤^0_y` by Transfer (4.4(b) with `F = F_0`). So

* (5.6) `𝓤^1_y-lim_w h_α(z,w,y) = ε^α_y(z)` for `z ∈ X_1∖{y}`.

For `y ∈ X_1'` and `α ∈ Ω` let

* (5.7) `â^<_α(y) = 𝓤^1_y-lim_w Ê_α(w;y)` and `â^>_α(y) = 𝓤^1_y-lim_w Ê_α(y;w)`.

These are `𝕄_α`-names for elements of `R`. In `W` let `a(y)` be the function on `χ` with values `a(y)(b) = (a^<_b(y), a^>_b(y))`, where

* (5.8) `a^<_b(y) = â^<_α(y)[G_α]` and `a^>_b(y) = â^>_α(y)[G_α]` for `α = c_b`.

*(Meaning: if `w < y` is typical and splits from `y` at level `b`, then `w` sees the colours `a^<_b(y)(v)` near `y`, and `y` sees the colours `a^>_b(y)(v)` near `w`.)* Then `a(y) ∈ (R×R)^χ ∩ V`. Put `Â_α(y) = (a(y))_α`, `B_α(y) = B_α(a(y))`. So

* (5.9) if `B_α(y)` is safe above `α`, then `a(y) = Â_α(y)[G_α]`.

**5.3. Layer 2.** For `t ∈ [X_1']^{≤3}` and `α ∈ Ω` let `F_2({y},α) = Â_α(y)`, and `F_2(t,α) = F_1(t,α)` if `|t| ≥ 2`; all other values are `∅`. By Lemma 3.3 there is a frame `𝔛_2` on a set `X_2 ⊆ X_1'` of order type `ν_2^+` which extends `𝔛_1` and captures `F_2`. Let `X_2'` be the set of limit points of `𝔛_2`.
For `y ∈ X_2'` let `𝓤^2_y` be an ultrafilter that converges to `y` in `𝔛_2` and is obtained from `𝓤^1_y` by Transfer (4.4(b) with `F = F_1`).

We have `X_2' ⊆ X_2 ⊆ X_1' ⊆ X_1 ⊆ X_0' ⊆ X_0`, and `X_2' ≠ ∅`.

**5.4. Lemma [proved].** Let `k ∈ {0,1,2}`, `y ∈ X_k'`, `Z ⊆ X_k∖{y}`, `|Z| < λ`, and `α ∈ Ω`. For `𝓤^k_y`-almost all `w` all the following statements hold.
Each of them is required for all choices of the points `z,z'` that occur in it, where `z,z' ∈ Z` and `z ≠ z'`; the statements in which no such point occurs (the last two equations of (iii), and (iv)) are required in any case, also if `Z = ∅`.

* (i) `w < y`, `w ∉ Z`, and `z < w` iff `z < y`;
* (ii) `h_α(z,w,y) = ε^α_y(z)` and `h_α(z,z',w) = h_α(z,z',y)`;
* (iii) if `k ≥ 1`: `Ê_α(w;z) = Ê_α(y;z)`, `Ê_α(z;w) = Ê_α(z;y)`, `Ê_α(w;y) = â^<_α(y)`, `Ê_α(y;w) = â^>_α(y)`;
* (iv) if `k = 2`: `Â_α(w) = Â_α(y)`.

*Proof.* (i) is contained in the definition of convergence. The second part of (ii), the first two equations of (iii), and (iv) follow from Lemma 4.2, because `𝔛_k` captures (the restrictions of) `F_0,…,F_k`; for (iii) use that by (i) the pairs `{w,z}` and `{y,z}` are ordered in the same way. The first part of (ii) is (5.3) for `k = 0`,
(5.6) for `k = 1`, and (4.1) for `F_1` together with (5.6) for `k = 2`. The last two equations of (iii) are (5.7) for `k = 1`, and (4.1) for `F_1`, `t = ∅`, together with (5.7) for `k = 2`. There are fewer than `λ` requirements, and `𝓤^k_y` is `λ`-complete. ∎

We say that `w` is *typical* for `(k,y,Z,α)` if (i)–(iv) hold.

**5.5. Shrinking.** Let `p = q⌢A` have top `α` and let `B` be the intersection of fewer than `λ` sets from `𝓕`. Then `p' = q⌢(A∩B) ≤ p` has the same top and the same index, and forces that `B` is safe above `α` (2.3). We say "shrink `p` to make these sets safe".
Combining (5.2), (5.4) and the definitions we get:

* (5.10) Let `α = c_v`. If `h_α(z,w,y) = ε^α_y(z)` and `B_α({z,w,y})` is safe above `α`, then `c(z,w,y) = E(z;y)(v)`.

## 6. The two cases

Fix `y ∈ X_2'`. Extend `p_0` to a condition `p_1` that has a top and decides `a(y)`; this is possible since `a(y) ∈ V`. So there is `a* ∈ V`, `a*(b) = (a*^<_b, a*^>_b)` for `b < χ`, with `p_1 ⊩ a(y) = a*`. Let `b_0` be the index of `p_1`. For `b < χ` put

`T_b = {v < χ : a*^<_b(v) = a*^>_b(v) = 0}`.

**6.1. Lemma [proved].** There is `β < χ` such that `T_b` is unbounded in `χ` for all `b ≥ β`.

*Proof.* Otherwise the set of all `b < χ` with `T_b` bounded is unbounded in `χ`. As `χ` is regular and `(2^ω)^+ < χ`, we can choose by recursion `b(ξ) < χ`, `ξ < (2^ω)^+`, such that `T_{b(ξ)}` is bounded, `b(0) > b_0`, and `b(ξ') > b(ξ)`, `b(ξ') > sup T_{b(ξ)}` for `ξ < ξ'`.
So for `ξ < ξ'` the pair `(a*^<_{b(ξ)}(b(ξ')), a*^>_{b(ξ)}(b(ξ')))` is not `(0,0)`. By (F4), `(2^ω)^+ → (3)²_ω`. So there are `b_1 < b_2 < b_3` above `b_0` and `(ε,ε') ≠ (0,0)` with

> (6.1)  `a*^<_{b_i}(b_k) = ε` and `a*^>_{b_i}(b_k) = ε'` for `1 ≤ i < k ≤ 3`.

We construct a condition below `p_0` which forces that some 4-element set is homogeneous in a colour `≠ 0`. This contradicts the choice of `p_0`.

*Case `ε ≠ 0`.* We choose `x_1,x_2,x_3 < y`, one at a time, together with conditions `p^1 ≥ p^2 ≥ p^3` below `p_1`; `p^i` has index `b_i`, and `α_i` is its top. This uses (2.2).

* Extend `p_1` to a condition with index `b_1` and top `α_1`. Let `x_1` be typical for `(1,y,∅,α_1)`. Shrink the condition to make `B_{α_1}(x_1;y)` safe; this is `p^1`. It forces `E(x_1;y) = Ê_{α_1}(x_1;y)[G_{α_1}] = â^<_{α_1}(y)[G_{α_1}] = a^<_{b_1}(y) = a*^<_{b_1}`.
* Extend `p^1` to a condition with index `b_2` and top `α_2`. Let `x_2` be typical for `(1,y,{x_1},α_2)`. Shrink the condition to make `B_{α_2}(x_2;y)` and `B_{α_2}({x_1,x_2,y})` safe; this is `p^2`. It forces `E(x_2;y) = a*^<_{b_2}` as before, and by (5.10) `c(x_1,x_2,y) = E(x_1;y)(b_2) = a*^<_{b_1}(b_2) = ε`.
* Extend `p^2` to a condition with index `b_3` and top `α_3`. Let `x_3` be typical for `(1,y,{x_1,x_2},α_3)`. Shrink the condition to make `B_{α_3}(t)` safe for all 3-element `t ⊆ {x_1,x_2,x_3,y}`; this is `p^3`. By (5.10) it forces `c(x_i,x_3,y) = E(x_i;y)(b_3) = a*^<_{b_i}(b_3) = ε` for `i = 1,2`. By typicality
  `h_{α_3}(x_1,x_2,x_3) = h_{α_3}(x_1,x_2,y)`, so `p^3 ⊩ c(x_1,x_2,x_3) = c(x_1,x_2,y) = ε`.

So `p^3` forces that `{x_1,x_2,x_3,y}` is homogeneous in the colour `ε ≠ 0`.

*Case `ε' ≠ 0`.* We choose `y > y_2 > y_1 > y_0` and `p^1 ≥ p^2 ≥ p^3` below `p_1`; again `p^i` has index `b_i` and top `α_i`.

* Extend `p_1` to a condition with index `b_1` and top `α_1`. Let `y_2 ∈ X_2` be typical for `(2,y,∅,α_1)`. Shrink the condition to make `B_{α_1}(y;y_2)`, `B_{α_1}(y)` and `B_{α_1}(y_2)` safe; this is `p^1`. It forces `E(y;y_2) = â^>_{α_1}(y)[G_{α_1}] = a^>_{b_1}(y) = a*^>_{b_1}`. As `Â_{α_1}(y_2) = Â_{α_1}(y)`, (5.9) gives `p^1 ⊩ a(y_2) = a(y) = a*`.
* Extend `p^1` to a condition with index `b_2` and top `α_2`. We have `y_2 ∈ X_2 ⊆ X_1'` and `y ∈ X_1`. Let `y_1 ∈ X_1` be typical for `(1,y_2,{y},α_2)`. Shrink the condition to make `B_{α_2}(y_2;y_1)`, `B_{α_2}(y;y_1)`, `B_{α_2}(y;y_2)` and `B_{α_2}({y,y_1,y_2})` safe; this is `p^2`. It forces
  `E(y_2;y_1) = â^>_{α_2}(y_2)[G_{α_2}] = a^>_{b_2}(y_2) = a*^>_{b_2}`; `E(y;y_1) = E(y;y_2) = a*^>_{b_1}`, because `Ê_{α_2}(y;y_1) = Ê_{α_2}(y;y_2)`; and by (5.10) `c(y,y_1,y_2) = E(y;y_2)(b_2) = a*^>_{b_1}(b_2) = ε'`.
* Extend `p^2` to a condition with index `b_3` and top `α_3`. We have `y_1 ∈ X_1 ⊆ X_0'` and `y,y_2 ∈ X_0`. Let `y_0 ∈ X_0` be typical for `(0,y_1,{y,y_2},α_3)`. Shrink the condition to make `B_{α_3}(t)` safe for all 3-element `t ⊆ {y,y_2,y_1,y_0}`; this is `p^3`. By (5.10) it forces `c(y,y_0,y_1) = E(y;y_1)(b_3) = a*^>_{b_1}(b_3) = ε'` and
  `c(y_2,y_0,y_1) = E(y_2;y_1)(b_3) = a*^>_{b_2}(b_3) = ε'`. As `h_{α_3}(y,y_2,y_0) = h_{α_3}(y,y_2,y_1)`, it also forces `c(y,y_2,y_0) = c(y,y_2,y_1) = ε'`.

So `p^3` forces that `{y,y_2,y_1,y_0}` is homogeneous in the colour `ε' ≠ 0`. ∎

**6.2. The branches.** By 6.1 fix `b` with `b_0 < b < χ` such that `T_b` is unbounded in `χ`. Extend `p_1` to a condition with index `b`; let `α` be its top. Choose by recursion `s_j ∈ X_2`, `j < χ`, such that

`s_j` is typical for `(2, y, {s_i : i < j}, α)`.

Let `s_χ = y`. By 5.4(i) the sequence `⟨s_j : j ≤ χ⟩` is strictly increasing. Shrink the condition to make all the sets `B_α(s_i;s_j)` (`i ≠ j`, both `≤ χ`) and `B_α({s_i,s_j,s_k})` (`i<j<k ≤ χ`) safe above `α`. Call the result `p_2 = q⌢A_2`.

* (6.2) `p_2 ⊩ E(s_i;s_j) = a*^<_b` and `E(s_j;s_i) = a*^>_b` for all `i < j ≤ χ`.
  *Proof.* If `j = χ`, this is typicality of `s_i`: `Ê_α(s_i;y) = â^<_α(y)`, `Ê_α(y;s_i) = â^>_α(y)`; and `p_2` forces that these names have the values `a^<_b(y) = a*^<_b` and `a^>_b(y) = a*^>_b`. If `j < χ`, then `Ê_α(s_i;s_j) = Ê_α(s_i;y)` and `Ê_α(s_j;s_i) = Ê_α(y;s_i)` by typicality of `s_j`.
* (6.3) `p_2 ⊩ c(s_i,s_j,s_k) = 0` for all `i < j < k ≤ χ`.
  *Proof.* By typicality of `s_k` (if `k < χ`), `c(s_i,s_j,s_k) = c(s_i,s_j,y)`. By (5.10) `c(s_i,s_j,y) = E(s_i;y)(b) = a*^<_b(b)`. So `{s_j : j ≤ χ}` is homogeneous in the colour `a*^<_b(b)`. It has more than 4 elements and `p_2 ≤ p_0`; so this colour is `0`.

**6.3. The clusters (in `V`).** We define an increasing continuous sequence of ordinals `ρ_ζ < λ` (`ζ < λ`), points `z_η ∈ X_1` (`η < λ`), and sets `H(j,ζ)` for `j < χ`, `ζ < λ`. Put `ρ_0 = χ+1` and `z_j = s_j` for `j ≤ χ`. Suppose that `ρ_ζ` and `z_η`, `η < ρ_ζ`, are defined. For `j < χ` let `Z(j,ζ) = {z_η : η < ρ_ζ}∖{s_j}`.
If `ζ ∉ Ω`, let `H(j,ζ) = ∅`. If `ζ ∈ Ω`, note that `s_j ∈ X_2 ⊆ X_1'`, and let `H(j,ζ) = {x_ι : ι < |ζ|} ⊆ X_1`, where the points `x_ι = x_ι(j,ζ)` are chosen by recursion on `ι` such that

* (6.4) `x_ι` is typical for `(1, s_j, Z(j,ζ) ∪ {x_{ι'} : ι' < ι}, ζ)`, and `ε^ζ_{s_j}(x_ι) = 𝓤^1_{s_j}-lim_w ε^ζ_{s_j}(w)`.

(The limit exists, because there are fewer than `λ` possible values.) Let `z_η`, `ρ_ζ ≤ η < ρ_{ζ+1}`, enumerate `⋃_{j<χ} H(j,ζ)` (if this set is empty, let `ρ_{ζ+1} = ρ_ζ+1` and `z_{ρ_ζ} = y`). Since `λ` is regular in `V`, all `ρ_ζ` are smaller than `λ`.

For `j < χ` and `ζ ∈ Ω` let `𝓑(j,ζ)` be the intersection of all `B_ζ(t)`, `t ∈ [Z(j,ζ) ∪ H(j,ζ) ∪ {s_j}]³`, and all `B_ζ(z;s_i)`, `i < χ`, `z ∈ Z(j,ζ) ∪ H(j,ζ) ∪ {s_j}`, `z ≠ s_i`. These are fewer than `λ` sets from `𝓕`, so `𝓑(j,ζ) ∈ 𝓕`. Let `K` be the set of all infinite cardinals `ζ < λ` with `ρ_ζ = ζ`; this is a club in `λ`. Since the measures `U(λ,i)` are normal,

`𝓑 = {ξ ∈ K : ξ ∈ 𝓑(j,ζ) for all j < χ and all ζ ∈ Ω ∩ ξ} ∈ 𝓕`.

Let `p_3 = q⌢(A_2 ∩ 𝓑)`. Then `p_3 ≤ p_2 ≤ p_0`.

**6.4. The homogeneous set.** Let `G ∋ p_3` be generic. In `W` choose a strictly increasing sequence `⟨v_j : j < χ⟩` of elements of `T_b` with `v_0 > b`. Let

`α_j = c_{v_j}`, `H_j = H(j,α_j)`, `H = ⋃_{j<χ} H_j`, `H_χ = {y}`.

By (2.3) `C∖(α+1) ⊆ 𝓑 ⊆ K`, where `α = c_b`. So for `j < χ`:

* `α_j ∈ Ω ∩ K`, hence `ρ_{α_j} = α_j` and `Z(j,α_j) = {z_η : η < α_j}∖{s_j}`. It contains all `s_i` with `i ≤ χ`, `i ≠ j`.
* If `i < j`, then `H_i ⊆ Z(j,α_j)`. For `H_i ⊆ {z_η : η < ρ_{α_i+1}}` and `ρ_{α_i+1} ≤ ρ_{α_j} = α_j`; and `s_j ∉ H_i`, because all elements of `H_i` are smaller than `s_i`.
* If `ξ ∈ C` and `ξ > α_j`, then `ξ ∈ 𝓑(j,α_j)`. So `𝓑(j,α_j)` is safe above `α_j`.

From this, (5.2), (5.5), (5.10) and (6.4) we get, for `j < χ`:

* (6.5) `c(z,x,s_j) = E(z;s_j)(v_j)` for `x ∈ H_j` and `z ∈ Z(j,α_j) ∪ {x' ∈ H_j : x' < x}`;
* (6.6) `c(z,z',x) = c(z,z',s_j)` for `x ∈ H_j` and different `z,z' ∈ Z(j,α_j) ∪ {x' ∈ H_j : x' < x}`;
* (6.7) `E(x;s_i) = E(s_j;s_i)` for `x ∈ H_j` and `i < χ`, `i ≠ j`.

(For (6.7): `Ê_{α_j}(x;s_i) = Ê_{α_j}(s_j;s_i)` by typicality, since `s_i ∈ Z(j,α_j)`; and `B_{α_j}(x;s_i)`, `B_{α_j}(s_j;s_i)` are safe above `α_j`.)

*Claim. `H ∪ {y}` is 0-homogeneous.* Let `t ⊆ H ∪ {y}` have 3 elements.

1. *`t = {x<x'<x''} ⊆ H_j`, `j < χ`.* By (6.6) and (6.5) `c(x,x',x'') = c(x,x',s_j) = E(x;s_j)(v_j)`. By (5.4) this is `ε^{α_j}_{s_j}(x)[G_{α_j}]`, which by (6.4) is the same for all `x ∈ H_j`. So `H_j` is homogeneous. Since `H_j` is infinite and `p_3 ≤ p_0`, the colour is `0`.
2. *`t = {z,x,x'}` with `x < x'` in `H_j`, `j < χ`, and `z ∈ H_i`, `i ≠ j`, `i ≤ χ`.*
   * If `i < j`, then `z ∈ Z(j,α_j)`. By (6.6) and (6.5) `c(z,x,x') = c(z,x,s_j) = E(z;s_j)(v_j)`. By (6.7), for the cluster `H_i`, and (6.2), `E(z;s_j) = E(s_i;s_j) = a*^<_b`. As `v_j ∈ T_b`, the colour is `0`.
   * If `i > j`, then `c(z,x,x') = c(s_i,x,x')`: this is trivial for `i = χ`, and for `i < χ` it is (6.6) for the cluster `H_i`, because `x,x' ∈ H_j ⊆ Z(i,α_i)`. Since `s_i ∈ Z(j,α_j)`, (6.6) and (6.5) give `c(s_i,x,x') = c(s_i,x,s_j) = E(s_i;s_j)(v_j)`, and this is `a*^>_b(v_j) = 0` by (6.2) and `v_j ∈ T_b`.
3. *`t = {z_i,z_j,z_k}` with `z_i ∈ H_i`, `z_j ∈ H_j`, `z_k ∈ H_k`, `i < j < k ≤ χ`.* We replace the three points by `s_k`, `s_j`, `s_i`, one at a time. `c(z_i,z_j,z_k) = c(z_i,z_j,s_k)` is trivial for `k = χ`, and otherwise it is (6.6) for `H_k`, because `z_i,z_j ∈ Z(k,α_k)`. Next `c(z_i,z_j,s_k) = c(z_i,s_j,s_k)` by (6.6) for `H_j`, because `z_i,s_k ∈ Z(j,α_j)`.
   Finally `c(z_i,s_j,s_k) = c(s_i,s_j,s_k)` by (6.6) for `H_i`, because `s_j,s_k ∈ Z(i,α_i)`. By (6.3) this is `0`.

*Order type.* By 5.4(i) the elements of `H_j` are smaller than `s_j` and larger than all `s_i`, `i < j`, and the enumeration `x_ι` of `H_j` is increasing. So `H_0 < H_1 < … < y`, and `H_j` has order type `|α_j|^V = α_j`. So the order type of `H` is the ordinal sum `Σ_{j<χ} α_j`. It is `λ`: it is at least `sup α_j = λ`, and every proper initial segment has size less than `λ` in `W`,
as it is contained in a union of `|j| < χ = cf λ` many sets of size `< λ`. Hence `H ∪ {y}` is a 0-homogeneous set of order type `λ+1`.

This proves (5.1), and with it Theorem 1(b) (in the form with the order type `λ+1`, hence also with a set of size `λ`). ∎

**6.5. Proof of Corollary 2.** By Theorem 1(b), `2^λ → (λ+1,(4)_ω)³` in `W`; so `2^λ → (κ_α+1)^3_{α<ω}` for `κ_0 = λ`, `κ_n = 3`, in the cardinal and in the ordinal reading. By Theorem 1(a), `λ ↛ (κ_α)²_{α<ω}`. ∎
