# Under V = L the negative stepping-up lemma holds for all parameters

**Erdős problem #1167, the other side.** `counterexample.md` shows that the implication of #1167 can fail. This file shows that it can also hold
for all parameters. Together: #1167 is independent of ZFC (if supercompact cardinals are consistent).

**The result is formally verified.** Theorem 3 is the Lean theorem `statement_of_gch_of_square`
([`lean/Erdos1167/MainB.lean`](lean/Erdos1167/MainB.lean)): GCH and `□_κ` for all singular `κ` imply the statement of Formal Conjectures. The Lean proof follows
this file, and it proves everything that is cited here except the theorems of Gödel and Jensen. So this file is an explanation; it is not needed to check that #1167 is independent. (The Lean theorem is applied below an inaccessible cardinal, see `proof.md`, section 3. The proof in this file needs only ZFC.)

Labels: **[proved]** means proved here in full; **[cited]** means quoted from the literature, with the source; **[remark]** marks comments on which nothing depends.

## 0. Statement

As in `counterexample.md`,

> (NSU)  if `λ ↛ (κ_α)^r_{α<γ}`, then `2^λ ↛ (κ_α + 1)^{r+1}_{α<γ}`.

"NSU holds for all parameters" means: for all finite `r ≥ 2`, all infinite cardinals `λ`, all `γ ≥ 2` and all cardinals `κ_α > r` (`α < γ`). This is the
intended form of #1167 (and the form of `erdos_1167` in Formal Conjectures). Without `γ ≥ 2` and `κ_α > r` there are trivial counterexamples.

`κ_α + 1` is a cardinal sum, as in EHMR84 (p. 132: *"Note that + always means cardinal addition"*) and in Formal Conjectures. Theorem 3 and Corollary 4 also hold if `κ_α + 1` is read as an ordinal, because for infinite `κ_α`
the negative relation with the target `κ_α` is stronger than the one with the order type `κ_α + 1`. Proposition 5 needs the cardinal reading.

**Theorem 3.** Assume GCH, and assume `□_κ` for every singular cardinal `κ` whose cofinality is the successor of a singular cardinal.
Then NSU holds for all parameters. In particular, NSU holds for all parameters if `V = L`.

**Corollary 4 (independence).** If "ZFC + there is a supercompact cardinal" is consistent, then ZFC neither proves nor refutes "NSU holds for all parameters". This is so
already for `r = 2`, `γ = ω`.

*Proof.* `V = L` is consistent with ZFC (Gödel) and implies GCH and `□_κ` for all infinite `κ` (Jensen); so by Theorem 3 ZFC does not refute NSU. By `counterexample.md`,
Corollary 2, ZFC does not prove it. ∎

**Proposition 5.** Assume GCH. Then NSU holds for all parameters if and only if

> (H)  `κ^+ ↛ (κ, (4)_{cf τ})³` for all singular cardinals `κ`, `τ` with `cf κ = τ^+`.

[remark] (H) is a conjecture of Erdős, Hajnal and Rado from 1965 (EHR65, p. 131, stated there under GCH: *"We conjecture that (5) is false when (6) holds"*). The first instance, `κ = ℵ_{ω_{ω+1}}`, `τ = ℵ_ω`, is their Problem 2, EHMR84 Problem 25.8 and Erdős problem #1218.
So under GCH problem #1167 is equivalent to that conjecture.

**What is known and what is new.** Almost everything here is known. Under GCH, EHMR84 Theorem 36.2 and Theorem 42.1 (both from Erdős–Hajnal–Rado 1965) decide all relations `κ → (λ_ξ)^r`
except "Exception 3" (p. 260), and the authors say on p. 233 that *"the only problem remaining open with GCH is of the type given in Problem 25.8"*. That case is (H). (Exception 3 is stated for all exponents `≥ 3`, but the larger ones reduce to exponent 3; see 2.2 and (K1).) So Proposition 5 is implicit in these sources; we have not seen it stated.
(H) was proved from GCH and square principles in the manuscript [D] (DotCSV, 20 December 2026); the proof in §3 is that proof, shortened for the full `□_κ`.
The case analysis in §2 is given in full, so that Theorem 3 can be checked without going through Chapters VIII and IX of EHMR84.
In this file only the bookkeeping is ours.
Erdős and Hajnal expected in 1974 (*Unsolved and solved problems in set theory*, p. 274) that *"a very general form of the stepping up lemma is true in L"*; this was said about the relation with square brackets.
For that relation Todorcevic (*Aronszajn trees and partitions*, Israel J. Math. 52 (1985) 53–58) proved from `□_λ` that `λ ↛ [κ_α]^r` implies `λ^+ ↛ [1+κ_α]^{r+1}` if the `κ_α`, `α > 0`, are infinite and regular (as reported by Komjáth, Bull. Symb. Logic 31 (2025), Problem 17; we have not read the original).

**Facts used [cited].**

* **(K1)** EHMR84 Lemma 24.1 (p. 132): NSU holds (in ZFC) if `r ≥ 4`; if all targets are finite; if `r = 3` and two targets are infinite, or some infinite target is regular;
  and if `r = 2`, two targets are infinite and one of them is regular. (For `r ≥ 4` this is d) and e) of the lemma.)
* **(K2)** Erdős–Hajnal–Rado 1965, Lemma 5E (p. 127) = (24.4) in EHMR84: if `λ` is infinite, `λ ↛ (κ_α)²_{α<γ}` and some `κ_α` is infinite and regular, then `2^λ ↛ (4,(κ_α+1)_{α<γ})³`.
* **(K3)** EHMR84 Corollary 25.7 (p. 144): if `κ` is infinite and `2^ρ ≥ cf κ`, then `2^κ ↛ (κ,(4)_ρ)³`. Relation (11), p. 142: `2^{2^ρ} ↛ (4)³_ρ` for infinite `ρ`.
* **(K4)** Erdős–Rado: `(2^ν)^+ → (ν^+)²_ν` for infinite `ν`. Erdős–Dushnik–Miller and Ramsey: `λ → (λ,ω)²` for infinite `λ`; `ω → (ω)^r_k` for finite `r,k`.
* **(K5)** `2^λ ↛ (λ^+, r+2)^{r+1}` for `r ≥ 2` (Erdős–Hajnal–Rado 1965, Theorem 11, p. 124; EHMR84 Lemma 24.1, relation (6), p. 132). So NSU holds if some target is larger than `λ`: any other target `κ_β` satisfies `κ_β + 1 ≥ r+2`.
* **(K6)** EHMR84 Lemma 24.1, relation (3), p. 132 (= Erdős–Hajnal–Rado 1965, Lemma 5D): if `λ` is infinite, all `κ_α ≥ 4`, and `λ ↛ (κ_α)³_{α<γ}`, then `2^λ ↛ ((5)_8,(κ_α+1)_{α<γ})⁴`.
* **(K7)** `2^κ ↛ (κ,5)⁴` for singular `κ`. Indeed `2^κ ↛ (κ)²_{cf κ}` by EHMR84 Corollary 19.8, relation (15), p. 109; and by EHMR84 Theorem 25.1, relation (4), p. 138, `2^κ ↛ (κ)²_θ` with `θ < κ` implies `2^κ ↛ (κ,5)⁴`.

By (K1) NSU holds for `r ≥ 4`. So only `r = 2` and `r = 3` are left; they are treated in §2.

## 1. Tools for pairs

**1.1. Lemma (ramification) [proved; standard].** Let `ν < τ` be infinite cardinals, `2^σ ≤ τ` for all `σ < τ`, `|γ| ≤ ν`, `J ⊆ γ`, `|J| < cf τ`, and `f : [τ^+]² → γ`. Then `f` has a homogeneous set of size `τ` in some colour `α ∈ J`,
or a homogeneous set of size `ν^+` in some colour `α ∉ J`.

*Proof.* For `y < τ^+` let `P(y)` be the set of all `x < y` such that `f(a,x) = f(a,y)` for all `a ∈ P(y) ∩ x` (recursion on `x`). Let `⟨p_η : η < ξ⟩` be the increasing enumeration of `P(y)` and `c_η = f(p_η,y)`. Then `p_η` is the least `x` which is larger than all
`p_ζ`, `ζ < η`, and satisfies `f(p_ζ,x) = c_ζ` for all `ζ < η`; and `y` is the least such `x` for `η = ξ`. So `y` is determined by the sequence `⟨c_η : η < ξ⟩`. Hence at most `Σ_{ξ<τ} |γ|^{|ξ|} ≤ Σ_{ξ<τ} 2^{max(|ξ|,ν)} ≤ τ` ordinals `y` have `|P(y)| < τ`.
Take `y < τ^+` with `|P(y)| ≥ τ`. For `α ∈ γ` let `P_α = {a ∈ P(y) : f(a,y) = α}`. If `a < x` are in `P_α`, then `f(a,x) = f(a,y) = α`; so `P_α` is homogeneous. If `|P_α| ≤ ν` for all `α ∉ J`, then `|⋃_{α∉J} P_α| ≤ ν < τ`, so `|⋃_{α∈J} P_α| ≥ τ`, and since
`|J| < cf τ`, some `P_α`, `α ∈ J`, has size `≥ τ`. ∎

**1.2. Lemma [proved; standard].** Let `χ` be regular, `μ` infinite, and `ν^μ < χ` for all cardinals `ν < χ`. Then `χ → (χ, (μ^+)_μ)²`.

*Proof.* Let `f : [χ]² → {0} ∪ {1+α : α < μ}`, and suppose that no set of size `μ^+` is homogeneous in a colour `1+α`. We have `μ^+ < χ`, so `S = {δ < χ : cf δ = μ^+}` is stationary. For `δ ∈ S` and `α < μ` let `A^α_δ` be a maximal subset of `{a < δ : f(a,δ) = 1+α}` that is
homogeneous in the colour `1+α`. Then `|A^α_δ| ≤ μ`, so `⋃_α A^α_δ` is bounded in `δ`. By Fodor's theorem there are `β < χ` and a stationary `S' ⊆ S∖(β+1)` with `⋃_α A^α_δ ⊆ β` for `δ ∈ S'`. As `|β|^μ < χ`, there is a stationary `S'' ⊆ S'` on which the sequence `⟨A^α_δ : α < μ⟩` is constant, say `⟨A^α⟩`.
If `δ < δ'` are in `S''` and `f(δ,δ') = 1+α`, then `A^α ∪ {δ}` is homogeneous in the colour `1+α` and contained in `{a < δ' : f(a,δ') = 1+α}`; this contradicts the maximality of `A^α_{δ'} = A^α`. So `S''` is 0-homogeneous, and `|S''| = χ`. ∎

**1.3. Lemma (transfer between `κ` and `cf κ`) [proved; standard: (a) is EHMR84 Corollary 21.2, p. 115; for (b) cf. EHR65 Lemma 4, pp. 113–114, and EHMR84 §28 and Theorem 35.4].** Let `κ` be singular, `χ = cf κ`, `α_1 < γ`.

(a) If `χ ↛ (κ'_α)²_{α<γ}` with `κ'_{α_1} = χ`, then `κ ↛ (κ''_α)²_{α<γ}`, where `κ''_{α_1} = κ` and `κ''_α = κ'_α` for `α ≠ α_1`. (Here `κ'_α ≥ 2`.)

(b) Let `κ` be a strong limit, `|γ| < κ`, and `sup_{α≠α_1} κ_α < κ`. If `κ ↛ (κ_α)²_{α<γ}` with `κ_{α_1} = κ`, then `χ ↛ (κ'_α)²_{α<γ}`, where `κ'_{α_1} = χ` and `κ'_α = κ_α` for `α ≠ α_1`.

*Proof.* (a) Let `κ` be the disjoint union of sets `B_i`, `i < χ`, of size `< κ`. Give a pair inside one `B_i` the colour `α_1`, and a pair between `B_i` and `B_j` the colour of `{i,j}`. A set that is homogeneous in the colour `α_1` meets fewer than `χ` sets `B_i`, so its size is `< κ`; a set homogeneous in another colour meets each `B_i` at most once.

(b) Let `f : [κ]² → γ`, and assume `χ → (κ'_α)²_{α<γ}`. Let `σ < κ` be infinite with `σ ≥ χ`, `σ ≥ |γ|` and `σ ≥ κ_α` for `α ≠ α_1`. As `κ` is a strong limit, we can choose cardinals `ν_i < κ` (`i < χ`), cofinal in `κ`, with `ν_0 ≥ 2^σ` and `ν_j ≥ 2^{d_j}` for `j > 0`, where `d_j = sup_{i<j} 2^{ν_i}`. Let `A_i ⊆ κ`, `i < χ`, be disjoint with `|A_i| = (2^{ν_i})^+`.
By (K4) there is `A'_i ⊆ A_i` of size `ν_i^+` on which `f` is constant. If the constant is a colour `α ≠ α_1`, then `A'_i` is a homogeneous set of size `≥ κ_α`, and we are done. So let it be `α_1` for all `i`.
For `y ∈ A'_j` consider the restriction of `f(·,y)` to `D_j = ⋃_{i<j} A'_i`. Since `|D_j| ≤ d_j` and `|γ| ≤ d_j`, there are at most `2^{d_j} ≤ ν_j` possibilities; so there is `A''_j ⊆ A'_j` of size `ν_j^+` such that `f(x,y) = g_j(x)` for all `x ∈ D_j`, `y ∈ A''_j`. (Let `A''_0 = A'_0`.) For `x ∈ A''_i` there are at most `|γ|^χ ≤ 2^σ ≤ ν_i` possibilities
for the sequence `⟨g_j(x) : i<j<χ⟩`; so it is constant on a set `A*_i ⊆ A''_i` of size `ν_i^+`. Thus there is `e : [χ]² → γ` with `f(x,y) = e(i,j)` for `x ∈ A*_i`, `y ∈ A*_j`, `i<j`. By assumption `e` has a homogeneous set `T` of size `χ` in the colour `α_1`, or of size `κ_α` in a colour `α ≠ α_1`. In the first case `⋃_{i∈T} A*_i` is `f`-homogeneous of size `κ`. In the
second case choose one point in each `A*_i`, `i ∈ T`. ∎

**1.4. Lemma (three colourings of the pairs of `τ^+`).** Let `τ` be singular, `θ = cf τ`, and let `⟨τ_j : j < θ⟩` be an increasing sequence of infinite cardinals with supremum `τ`.

(a) [proved; known: EHMR84, relation (20.8), p. 113, from Corollary 19.7, p. 108] `τ^+ ↛ (τ^+, θ^+)²`.

(b) [proved; known: EHMR84 Theorem 19.9, p. 110, and König's theorem] There is a colouring `[τ^+]² → θ` such that every homogeneous set in the colour `j` has size `≤ τ_j`.

(c) [proved; Erdős–Hajnal–Rado, cf. EHMR84 Theorem 20.2, p. 110] If `2^τ = τ^+`, there is `e : [τ^+]² → {0} ∪ {1+j : j < θ}` such that no 3-element set is homogeneous in a colour `1+j`, and

> (1)  for every `A ⊆ τ^+` with `|A| = τ` there is `t_A < τ^+` such that for every `β` with `t_A < β < τ^+` there is `α ∈ A`, `α < β`, with `e(α,β) ≠ 0`.

In particular every 0-homogeneous set for `e` is bounded in `τ^+`; so `τ^+ ↛ (τ^+,(3)_θ)²`.

*Proof.* By König's theorem there are different functions `h_ξ ∈ ∏_{j<θ} τ_j`, `ξ < τ^+`. Let `δ(ξ,η)` be the least `j` with `h_ξ(j) ≠ h_η(j)`.

(b) Colour `{ξ,η}` with `δ(ξ,η)`. If `X` is homogeneous in the colour `j`, then `ξ ↦ h_ξ(j)` is one-to-one on `X`.

(a) For `ξ < η` and `j = δ(ξ,η)` let the colour be `0` if `h_ξ(j) < h_η(j)`, and `1` otherwise. Let `X` be homogeneous in the colour `0` and of order type `σ = τ^+`, or homogeneous in the colour `1` and of order type `σ = θ^+`. By induction on `j < θ` we see that `h_ξ(j)` is constant for all `ξ` in some end segment of `X`: since `σ > θ` is regular, all `h_ξ` with `ξ` in some end segment `X_j` of `X`
agree below `j`; so `h_ξ(j)` is weakly increasing on `X_j` (colour `0`) or weakly decreasing (colour `1`); in the first case it takes at most `τ_j < σ` values, in the second case finitely many; so it is constant on an end segment. As `σ > θ` is regular, all `h_ξ` with `ξ` in some end segment of `X` are equal: a contradiction.

(c) As `(τ^+)^τ = 2^τ = τ^+`, let `⟨A_ξ : ξ < τ^+⟩` enumerate all subsets of `τ^+` of size `τ`. For `β < τ^+` write `{ξ < β : A_ξ ⊆ β}` as the union of sets `K_{β,j}`, `j < θ`, with `|K_{β,j}| ≤ τ_j`. By recursion on `β` we choose sets `F_j(β) ⊆ β`, `j < θ`, such that `|F_j(β)| ≤ τ_j`, no pair from `F_j(β)` has `e`-colour `1+j`, and `F_j(β) ∩ A_ξ ≠ ∅` for all `ξ ∈ K_{β,j}`. For `α < β` we let
`e(α,β) = 1+j` for the least `j` with `α ∈ F_j(β)`, and `e(α,β) = 0` if there is no such `j`.

*The sets exist.* Let `e` be defined on `[β]²`, and let `j < θ`. For `x < β` let `f(x) = {α < x : e(α,x) = 1+j}`; this is a subset of `F_j(x)`, so `|f(x)| ≤ τ_j`. Call `Y ⊆ β` *free* if no pair from `Y` has the colour `1+j`. We define disjoint free sets `Y_i ⊆ β` with `|Y_i| ≤ τ_j` for `i < τ_j^+`. If `Y_{i'}`, `i' < i`, are given, go through the elements `ξ` of `K_{β,j}` in some well-order, and
whenever `A_ξ` does not meet the set constructed so far in this round, add to it one element of `A_ξ∖⋃_{i'<i} Y_{i'}` that keeps it free, if there is one. The final set is `Y_i`. We claim that some `Y_i` meets all `A_ξ`, `ξ ∈ K_{β,j}`; it can be taken as `F_j(β)`. Otherwise, as `|K_{β,j}| ≤ τ_j`, there are `ξ ∈ K_{β,j}` and `M ⊆ τ_j^+`, `|M| = τ_j^+`, with `Y_i ∩ A_ξ = ∅` for `i ∈ M`. The set of all elements of
`Y_i` and of `f(y)`, `y ∈ Y_i`, `i < τ_j^+`, has size `≤ τ_j^+ < τ = |A_ξ|`. Let `x ∈ A_ξ` be outside this set. Let `i ∈ M`. When `ξ` was considered in round `i`, the set constructed so far did not meet `A_ξ`, and no element of `A_ξ` was added to it. So no element of `A_ξ∖⋃_{i'<i} Y_{i'}` kept it free; in particular `x` did not. Hence `Y_i ∪ {x}` is not free. As `x ∉ f(y)` for `y ∈ Y_i`, `f(x) ∩ Y_i ≠ ∅`. This holds for `τ_j^+` disjoint sets `Y_i`; so `|f(x)| ≥ τ_j^+`: a contradiction.

*The colouring is as required.* If `α < α' < β` and `e(α,β) = e(α',β) = 1+j`, then `α,α' ∈ F_j(β)`, so `e(α,α') ≠ 1+j`. If `A = A_ξ` and `β > t_A := max(ξ, sup A)`, then `ξ ∈ K_{β,j}` for some `j`, and any `α ∈ A ∩ F_j(β)` satisfies `e(α,β) ≠ 0`. If an unbounded `D ⊆ τ^+` were 0-homogeneous, take `A ⊆ D`, `|A| = τ`, and `β ∈ D`, `β > t_A`: a contradiction to (1). ∎

## 2. Exponents 2 and 3 under GCH

**2.1. Theorem [proved from the cited facts].** Assume GCH. Let `λ` be infinite, `γ ≥ 2`, `κ_α ≥ 3` for `α < γ`, and `λ ↛ (κ_α)²_{α<γ}`. Then `2^λ ↛ (κ_α+1)³_{α<γ}`, except possibly in the following case:

> (E) exactly one target `κ` is infinite; `λ = κ` is singular; `cf κ = τ^+` with `τ` singular; and the number `μ` of the other colours satisfies `cf τ ≤ μ < τ`.

In case (E) the conclusion follows if `κ^+ ↛ (κ,(4)_{cf τ})³`.

*Proof.* The last sentence is clear: `2^κ = κ^+`; use `cf τ ≤ μ` of the finite colours for the `cf τ` colours with target 4. (Every finite target satisfies `κ_α + 1 ≥ 4`.)

If some `κ_α > λ`, use (K5). So let all `κ_α ≤ λ`. Let `I = {α : κ_α ≥ ω}`, `F = γ∖I`. If `I = ∅`, use (K1).

**One infinite target.** Let `I = {α_1}`, `κ = κ_{α_1} ≤ λ`, `μ = |F| ≥ 1`.

*`μ` is finite.* Then `λ → (κ_α)²_{α<γ}`: by (K4) `λ → (λ,ω)²`; so if there is no homogeneous set of size `λ` in the colour `α_1`, there is an infinite set without pairs of this colour, and Ramsey's theorem applies to it. So this case does not occur.

*`μ` is infinite and `κ` is regular.* We free one finite colour. As `F` is infinite, there is a sequence `β_0, β_1, β_2, …` of different elements of `F` with `κ_{β_0} ≤ κ_{β_1} ≤ …`. Let `σ : γ → γ∖{β_0}` map `β_n` to `β_{n+1}` and every other colour to itself. If `f` witnesses `λ ↛ (κ_α)²_{α<γ}`, then `σ∘f` witnesses `λ ↛ (κ_α)²_{α≠β_0}`,
because `σ` is one-to-one and does not decrease the targets. By (K2) `2^λ ↛ (4,(κ_α+1)_{α≠β_0})³`, and we give the new colour the name `β_0`; here `κ_{β_0} + 1 ≥ 4`.

*`μ` is infinite, `κ` is singular.*
* If `λ ≤ 2^μ`, then `2^λ ↛ (4)³_μ` by (K3), and this is enough. So let `λ > 2^μ = μ^+`.
* If `κ ≤ μ^+`, then (K4), `(2^μ)^+ → (μ^+)²_μ`, contradicts `λ ↛ (κ_α)²`. So `κ > μ^+`.
* If `λ > κ`, then 1.1 with `τ := κ`, `ν := μ`, `J := {α_1}` gives a homogeneous set of size `κ` in the colour `α_1` or an infinite one in another colour: a contradiction. So `λ = κ`.
* If `cf κ ≤ μ^+ = 2^μ`, then `2^κ ↛ (κ,(4)_μ)³` by (K3), and this is enough.
* Let `χ = cf κ > μ^+`. Under GCH `κ` is a strong limit. By 1.3(b) (note `|γ| = μ < κ`, and the other targets are `< ω`) `χ ↛ (χ,(κ_α)_{α∈F})²`. So by 1.2 there is `ν < χ` with `ν^μ ≥ χ`. As `ν^μ ≤ max(ν,μ)^+` under GCH and `μ^+ < χ`, it follows that `χ = ν^+` and `ν^μ > ν > μ`. Under GCH this means `cf ν ≤ μ`. So `τ = ν` is singular and we are in case (E).

**At least two infinite targets.** If one of them is regular, use (K1). So let all `κ_α`, `α ∈ I`, be singular; in particular `λ > ω`. We shall show that

> (2)  there are cardinals `κ'_α ≤ κ_α` (`α < γ`), all `κ'_α` with `α ∈ I` infinite and at least one of these regular, with `λ ↛ (κ'_α)²_{α<γ}`.

Then `2^λ ↛ (κ'_α+1)³_{α<γ}` by (K1), and the theorem follows. Below we only define `κ'_α` for the colours that are used; for the others let `κ'_α = κ_α`.

Let `ρ = |γ|`. If `ρ` is infinite and `λ ≤ 2^ρ`, colour the pairs of `λ` different elements of `2^ρ` with the least coordinate at which they differ. No 3-element set is homogeneous. So we can take `κ'_α = ω` for all `α ∈ I`. From now on

> (3)  `ρ` is finite, or `λ > 2^ρ = ρ^+`.

In particular `ρ < λ`. We consider three cases.

*Case 1: `λ = τ^+`.* Then `ρ < τ`, and `κ_α ≤ τ` for `α ∈ I`. Suppose first that there is an infinite `ν` with `ρ ≤ ν < τ` such that `J = {α : κ_α > ν}` has size `< cf τ`. Then 1.1 gives a homogeneous set of size `τ ≥ κ_α` in a colour `α ∈ J`, or of size `ν^+ > κ_α` in a colour `α ∉ J`: a contradiction. So for every `ν < τ` there are at least `cf τ` many `α ∈ I` with `κ_α > ν` (apply this to `max(ν,ρ,ω) < τ`).
It follows that `cf τ ≤ ρ < τ`; so `τ` is singular. Let `⟨τ_j : j < θ⟩` be as in 1.4. Choose by recursion different `α_j ∈ I`, `j < θ`, with `κ_{α_j} > τ_j^+`. Use 1.4(b) with the colour names `α_j`, and let `κ'_{α_j} = τ_j^+`. This gives (2).

*Case 2: `λ` is regular and not a successor cardinal.* Then `κ_α < λ` for `α ∈ I`, and `ρ < λ`; so there is an infinite `ν < λ` with `ν ≥ ρ` and `ν ≥ κ_α` for all `α`. As `(2^ν)^+ < λ`, (K4) gives a homogeneous set of size `ν^+`: a contradiction. So this case does not occur.

*Case 3: `λ` is singular.* Then `λ` is a strong limit. Let `χ = cf λ`.

* *3a. `sup_{α∈I} κ_α < λ`.* This is impossible, as in Case 2.
* *3b. All `κ_α < λ`, but `sup_{α∈I} κ_α = λ`.* Let `λ` be the disjoint union of sets `B_i`, `i < χ`, with `χ ≤ |B_i| < λ`. We can choose different `α* , α_i ∈ I` (`i < χ`) with `κ_{α*} > χ^+` and `κ_{α_i} > |B_i|^+`, because the `κ_α` are unbounded in `λ`, and any set of fewer than `χ` of them is bounded. Colour the pairs inside `B_i` with `α_i` and all other pairs with `α*`. This gives (2) with `κ'_{α_i} = |B_i|^+` and `κ'_{α*} = χ^+`.
* *3c. `κ_{α_1} = λ` for some `α_1`, and `κ_{α_0} > χ` for some `α_0 ∈ I∖{α_1}`.* Colour the pairs inside `B_i` (as in 3b) with `α_1` and all other pairs with `α_0`. This gives (2) with `κ'_{α_1} = λ` and `κ'_{α_0} = χ^+ ≤ κ_{α_0}`.
* *3d. `κ_{α_1} = λ`, and `κ_α ≤ χ` for all `α ∈ I∖{α_1}`.* As these `κ_α` are singular, `κ_α < χ`; and there is at least one such `α`, so `χ > ω`. By 1.3(b) (note `ρ < λ`, and the other targets are `≤ χ < λ`) `χ ↛ (χ,(κ_α)_{α≠α_1})²` (the target `χ` belongs to the colour `α_1`). By 1.3(a) it is enough to show

  > (4)  `χ ↛ (χ,(κ'_α)_{α≠α_1})²` for some `κ'_α ≤ κ_α`, where all `κ'_α`, `α ∈ I∖{α_1}`, are infinite and at least one of them is regular.

  Let `ρ'` be the number of the colours `α ≠ α_1`. If `ρ'` is infinite and `χ ≤ 2^{ρ'}`, colour the pairs of `χ` with these colours so that no 3-element set is homogeneous, and let `κ'_α = ω` for `α ∈ I∖{α_1}`. So let `ρ'` be finite or `χ > 2^{ρ'}`. Then `ρ' < χ`, and as `χ` is regular, there is an infinite `μ' < χ` with `μ' ≥ ρ'` and `μ' ≥ κ_α` for all `α ≠ α_1`; let `μ'` be the least one.
  If `ν^{μ'} < χ` for all `ν < χ`, then 1.2 contradicts `χ ↛ (χ,(κ_α)_{α≠α_1})²`. So `χ ≤ ν^{μ'} ≤ max(ν,μ')^+` for some `ν < χ` (GCH). Hence `χ = τ^+` for `τ = max(ν,μ')`, and `cf τ ≤ μ' ≤ τ`: this is clear if `μ' = τ`, and if `μ' < τ = ν`, then `τ^{μ'} > τ`, which under GCH means `cf τ ≤ μ'`.

  *`τ` is singular.* Suppose that `τ` is regular. Then `μ' = τ`. We have `τ > ω`, because there is a singular `κ_α ≤ τ`. Also `ρ' < τ`: this is clear if `ρ'` is finite, and otherwise it follows from `τ^+ = χ > 2^{ρ'}`. For `α ≠ α_1` we have `κ_α < τ`, because `κ_α ≤ τ` is finite or singular. As `τ` is regular, the supremum of these fewer than `τ` cardinals is `< τ`. So `μ' < τ` by the choice of `μ'`: a contradiction.

  Let `θ = cf τ`. If `κ_{α_0} > θ` for some `α_0 ∈ I∖{α_1}`, then 1.4(a), with the names `α_1`, `α_0` for the colours `0`, `1`, gives (4) with `κ'_{α_0} = θ^+`. Otherwise `κ_α < θ` for all `α ∈ I∖{α_1}`, because `θ` is regular; in particular `θ > ω`. If also `ρ' < θ`, then `μ' < θ` by the choice of `μ'`: this contradicts `cf τ ≤ μ'`. So `ρ' ≥ θ`. By 1.4(c) (`2^τ = τ^+`), with `α_1` as the name of the colour `0` and `θ` of the other colours
  as names for the colours `1+j`, we get (4) with `κ'_α = ω` for all `α ∈ I∖{α_1}`. ∎

**2.2. Proposition (exponent 3) [proved from the cited facts].** Assume GCH. Let `λ` be infinite, `γ ≥ 2`, `κ_α ≥ 4` for `α < γ`, and `λ ↛ (κ_α)³_{α<γ}`. Then `2^λ ↛ (κ_α+1)⁴_{α<γ}`.

*Proof.* By (K5) we may assume that all `κ_α ≤ λ`, and by (K1) that exactly one target `κ = κ_{α_1}` is infinite and that `κ` is singular. Let `F = γ∖{α_1}`; so `F ≠ ∅`.

*`F` is infinite.* As in 2.1 we free colours, now eight. There are different `β_0, β_1, β_2, …` in `F` with `κ_{β_0} ≤ κ_{β_1} ≤ …`. Let `σ` map `β_n` to `β_{n+8}` and every other colour to itself. If `f` witnesses `λ ↛ (κ_α)³_{α<γ}`, then `σ∘f` witnesses `λ ↛ (κ_α)³_{α ≠ β_0,…,β_7}`.
By (K6) `2^λ ↛ ((5)_8,(κ_α+1)_{α ≠ β_0,…,β_7})⁴`. Give the eight new colours the names `β_0,…,β_7`; here `κ_{β_n} + 1 ≥ 5`.

*`F` is finite.* We show first that `λ = κ`. Suppose that `λ > κ`, and let `f : [κ^+]³ → γ` be a restriction of a witness of `λ ↛ (κ_α)³`. For `y < κ^+` let `P(y)` be the set of all `x < y` such that `f(a,b,x) = f(a,b,y)` for all `a < b` in `P(y) ∩ x` (recursion on `x`). Let `⟨p_η : η < ξ⟩` be the increasing enumeration of `P(y)` and
`c_{ζ,ζ'} = f(p_ζ,p_{ζ'},y)` for `ζ < ζ' < ξ`. As in 1.1, `p_η` is the least `x` which is larger than all `p_ζ`, `ζ < η`, and satisfies `f(p_ζ,p_{ζ'},x) = c_{ζ,ζ'}` for all `ζ < ζ' < η`, and `y` is the least such `x` for `η = ξ`. So `y` is determined by the sequence `⟨c_{ζ,ζ'}⟩`. As `|γ| < ω`, at most `Σ_{ξ<κ} max(2^{|ξ|},ω) ≤ κ` ordinals `y`
have `|P(y)| < κ`. Take `y < κ^+` with `|P(y)| ≥ κ`, and let `g(a,b) = f(a,b,y)` for `a < b` in `P(y)`. By (K4) there is `B ⊆ P(y)` such that either `|B| = κ` and `g` is constantly `α_1` on `[B]²`, or `B` is infinite and `g` is constant on `[B]²` with a value in `F` (Erdős–Dushnik–Miller, and Ramsey's theorem for the finite set `F`). If `a < b < x` are in `B`, then `f(a,b,x) = f(a,b,y) = g(a,b)`, because `x ∈ P(y)`.
So `B` is homogeneous for `f`, of size `κ` in the colour `α_1` or infinite in a colour of `F`: a contradiction.

So `λ = κ`. By (K7) `2^κ ↛ (κ,5)⁴`; use `α_1` and one element `β` of `F` as the names of the two colours. Here `κ_β + 1 ≥ 5`. ∎

## 3. The remaining case

**3.1. Theorem (DotCSV [D]).** Let `κ` and `τ` be singular cardinals, `cf κ = χ = τ^+ = 2^τ`, `θ = cf τ`, and assume `□_κ`. Then `κ^+ ↛ (κ,(4)_θ)³`.

[D] is the manuscript *Walks and a partition problem at singular cardinals* of 20 December 2026 (github.com/dotcsv/ErdosProblems, folder `problems/1218`). It proves this from weaker forms of square. According to the manuscript, its mathematics and its text are the work of OpenAI Codex, and DotCSV initiated the investigation;
according to its README, the two conditional implications are checked in Lean, and specialist peer review is still missing. The two tests in 3.3 come from notes of Svyable, as [D] says.
We give a complete proof, so that nothing here depends on that manuscript. It is shorter because we use the full `□_κ`.

*Proof [proved].*

**3.2. The function `q`.** Let `⟨C_t : t < κ^+ a limit ordinal⟩` be a `□_κ`-sequence: `C_t` is a club in `t` of order type `≤ κ`, and `C_δ = C_t ∩ δ` for every limit point `δ < t` of `C_t`. Let `C_{s+1} = {s}`. Let `⟨m_i : i < χ⟩` be an increasing sequence of infinite cardinals, cofinal in `κ`, with `m_0 ≥ χ`.
For a cardinal `σ < κ` let `a(σ)` be the least `i` with `σ ≤ m_i`. For `x < z < κ^+` let the *walk* from `z` to `x` be the sequence `z = t_0 > t_1 > … > t_n = x` with `t_{l+1} = min(C_{t_l}∖x)`. It is finite, because the `t_l` decrease. Let

`q(x,z) = max{a(|C_{t_l} ∩ x|) : l < n} < χ`.

This is defined, since `C_{t_l} ∩ x` is a proper initial segment of `C_{t_l}`, so it has size `< κ`.

* **(5)** `|{x < z : q(x,z) ≤ i}| < κ` for all `z < κ^+`, `i < χ`.
  *Proof.* If `q(x,z) ≤ i`, then `t_{l+1}` is the element of `C_{t_l}` whose position is the order type of `C_{t_l} ∩ x`, an ordinal `< m_i^+`. So `x` is determined by `z` and a finite sequence of ordinals `< m_i^+`. There are at most `m_i^+` such `x`. ∎
* **(6)** For every limit ordinal `δ < z < κ^+` there are `η_z < δ` and `s_z < χ` such that `q(x,z) = max{s_z, q(x,δ)}` for all `x` with `η_z < x < δ`.
  *Proof.* Let `z = t_0 > … > t_n = δ` be the walk from `z` to `δ`. For `l < n−1` we have `δ ∉ C_{t_l}`, because `t_{l+1} > δ`. So `C_{t_l} ∩ δ` is bounded in `δ`, since `C_{t_l}` is closed in `t_l`. Let `η_z < δ` be a bound for these finitely many sets. If `η_z < x < δ`, then `C_{t_l} ∩ x = C_{t_l} ∩ δ` for `l < n−1`; so the walk from `z` to `x` also begins with
  `t_0,…,t_{n−1}`, and these terms contribute `a(|C_{t_l} ∩ δ|)`, `l < n−1`. Consider `t = t_{n−1}`; here `δ ∈ C_t`.
  If `C_t ∩ δ` is bounded in `δ`, increase `η_z` so that it is a bound for this set too. Then the walk to `x` passes from `t` to `δ`, and `(6)` holds with `s_z = max{a(|C_{t_l} ∩ δ|) : l < n} = q(δ,z)`.
  If `C_t ∩ δ` is unbounded in `δ`, then `C_t ∩ δ = C_δ`. So `C_t ∩ x = C_δ ∩ x` and `min(C_t∖x) = min(C_δ∖x)`: from `t` the walk to `x` continues in the same way as the walk from `δ` to `x`, and with the same first value. So `(6)` holds with `s_z = max{a(|C_{t_l} ∩ δ|) : l < n−1}` (and `s_z = 0` if `n = 1`). ∎

**3.3. The colouring.** Let `e : [χ]² → {0} ∪ {1+j : j < θ}` be as in 1.4(c), and put `e(i,i) = 0`. For `x<y<z<κ^+` let

* `d(x,y,z) = (1,j)` if `e(q(x,y),q(x,z)) = 1+j`;
* otherwise `d(x,y,z) = (2,j)` if `e(q(x,z),q(y,z)) = 1+j`;
* and `d(x,y,z) = 0` otherwise.

There are `θ` colours different from `0`. No 4-element set `{x<y<z<w}` is homogeneous in the colour `(1,j)`: the triples `xyz`, `xyw`, `xzw` would give an `e`-homogeneous triple `{q(x,y),q(x,z),q(x,w)}` in the colour `1+j`. (These numbers are different, since `e(i,i) = 0`.) No such set is homogeneous in the colour `(2,j)`: the triples `xyw`, `xzw`, `yzw` would give the homogeneous triple `{q(x,w),q(y,w),q(z,w)}`.

**3.4. There is no 0-homogeneous set of size `κ`.** Suppose that `H ⊆ κ^+` is one.

*(i)* For `z ∈ H` the set `{q(x,z) : x ∈ H∩z}` is 0-homogeneous for `e`, by the second test. So it is bounded in `χ` by 1.4(c), and `|H∩z| < κ` by (5). Hence `H` has order type `κ`. Let `ξ = sup H`. Then `ξ < κ^+` and `cf ξ = χ`.

*(ii)* For `x ∈ H` the set `{q(x,z) : z ∈ H, z > x}` is 0-homogeneous for `e`, by the first test. So its supremum `r(x)` is smaller than `χ`.

*(iii)* Let `J ⊆ H` be cofinal in `ξ` of order type `χ`. We choose by recursion `x_i ∈ H`, `i < χ`, strictly increasing and cofinal in `ξ`, such that

> (7)  `q(x_{i'},z) ≤ r(x_{i'}) < q(x_i,z)` for all `i' < i < χ` and all `z ∈ J` with `z > x_i`.

Let `x_{i'}`, `i' < i`, be given, and `k = sup_{i'<i} r(x_{i'}) < χ`. By (5) `⋃_{z∈J} {x < z : q(x,z) ≤ k}` has size `< κ`: the bound in (5) is `m_k^+`, and `|J| = χ ≤ m_0`. Also every proper initial segment of `H` has size `< κ`. So there is `x_i ∈ H` outside this union, larger than all `x_{i'}`, `i' < i`, and larger than the `i`-th element of `J`.
By (7) `r(x_{i'}) < r(x_i)` for `i' < i`.

*(iv)* Let `δ = sup_{i<τ} x_i`. This is a limit ordinal, `δ < ξ`, and `cf δ = cf τ = θ`. Let `z ∈ J`, `z > δ`, and take `η_z`, `s_z` from (6). There is `i < τ` with `x_i > η_z`. Since `|J| = χ > τ` is regular, there are `i_0 < τ` and `J' ⊆ J`, `|J'| = χ`, such that `z > δ` and `x_{i_0} > η_z` for all `z ∈ J'`.
By (6) `s_z ≤ q(x_{i_0},z) ≤ r(x_{i_0}) < χ` for `z ∈ J'`. So there are `s < χ` and `J'' ⊆ J'`, `|J''| = χ`, with `s_z = s` for all `z ∈ J''`. Let `a_i = max{s, q(x_i,δ)}` for `i_0 ≤ i < τ`. By (6)

> (8)  `q(x_i,z) = a_i` for all `z ∈ J''` and all `i` with `i_0 ≤ i < τ`.

By (7) the `a_i` are strictly increasing. So `A = {a_i : i_0 ≤ i < τ}` has size `τ`. Let `t_A` be as in (1).

*(v)* As `⟨r(x_i) : i < χ⟩` is strictly increasing, there is `i'` with `τ ≤ i' < χ` and `r(x_{i'}) ≥ t_A`. Let `i = i'+1`, and choose `z ∈ J''` with `z > x_i`. By (7) `β = q(x_i,z) > t_A`. By (1) there is `a_k ∈ A` with `e(a_k,β) ≠ 0`. By (8) `a_k = q(x_k,z)`, where `k < τ < i`. So `x_k < x_i < z` are elements of `H` with `e(q(x_k,z),q(x_i,z)) ≠ 0`, and `d(x_k,x_i,z) ≠ 0`: a contradiction. ∎

## 4. Proofs of Theorem 3 and Proposition 5

*Theorem 3.* Let GCH hold. For `r ≥ 4` use (K1), for `r = 3` use Proposition 2.2. For `r = 2` use Theorem 2.1; in case (E) `κ^+ ↛ (κ,(4)_{cf τ})³` holds by `□_κ` and Theorem 3.1. ∎

*Proposition 5.* The same proof with (H) in place of Theorem 3.1 shows that (H) implies NSU. Conversely, let NSU hold for all parameters, and let `κ,τ` be singular with `cf κ = τ^+`. By 1.4(c) `τ^+ ↛ (τ^+,(3)_{cf τ})²`, so `κ ↛ (κ,(3)_{cf τ})²` by 1.3(a). By NSU `κ^+ = 2^κ ↛ (κ,(4)_{cf τ})³`. (For the first instance this is the discussion in EHMR84, p. 144: relations (14)–(16) there.) ∎

[remark] In the model of `counterexample.md` GCH fails. By Proposition 5, a model in which NSU fails and GCH holds would refute an instance of (H). Whether this is possible is open, as far as we know; it is the question of #1218 for all such `κ`.
By Corollary 8 of [D] (an application of a theorem of Sargsyan) a counterexample to (H) under GCH would imply that there is a non-tame mouse; so it would need large cardinals.

## References

* [EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*, Acta Math. Acad. Sci. Hungar. 16 (1965) 93–196.
* [EHMR84] P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition relations for cardinals*, North-Holland / Akadémiai Kiadó 1984.
* [J72] R. B. Jensen, *The fine structure of the constructible hierarchy*, Ann. Math. Logic 4 (1972) 229–308. (GCH and `□_κ` in `L`.)
* [D] DotCSV, *Walks and a partition problem at singular cardinals*, manuscript, 20 December 2026, https://github.com/dotcsv/ErdosProblems/tree/main/problems/1218.
