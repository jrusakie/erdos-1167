# Erdős Problem #1167: what can be proved in ZFC

The main result of this repository is in [`proof.md`](proof.md): #1167 is independent of
ZFC (if supercompact cardinals are consistent). This file does not depend on it, and the main
result does not depend on this file. Here we collect the cases of #1167 that hold in ZFC
outright. Some of them are new. The file was written first, when the question was still open
for us; until 2026-12-22 it was called `proof.md`, and the reviews 1–3 in `notes/` use that
name.

Status tags: **[demostrado]** = proved here in full; **[citado]** = quoted from the literature
with a precise reference (statement number and page), checked on the page images of the
scans; **[heurístico]** = explanation only, not used as a proof step. Each result also says
whether it is **known** (with the source), **easy** (a short combination of known results)
or **new here** (not found in EHR65, ErHa71, EHMR84 or the later sources listed in
RESEARCH.md §2).

**What is new: Section 2.**
* **Theorem A** is a negative stepping-up lemma from pairs to triples for colourings that
  come from a linear order (Sierpiński-type colourings). Unlike EHMR84 Lemma 24.1 a), it
  needs no regular target.
* **Theorem C** applies it to singular targets. If `κ` is singular and
  `cf κ ↛ (cf κ)^2_2`, then `2^{2^{<κ}} ↛ (κ)^3_2` and `2^{2^{<κ}} ↛ (κ,5)^4`. This is new
  only when `2^{<κ} > κ` and `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ`; otherwise both
  relations follow from known results. The closest known result, EHMR84 Corollary 25.9,
  gives `2^{2^{<κ}} ↛ (κ, κ, (4)_ρ)^3` with `ρ` extra colours.

Consequences:
* **Corollary D:** EHMR84 Problems 40.4 and 40.6(ii) have positive answers in ZFC.
* **Theorem 9 (`r = 3`):** NSU is proved in ZFC except in one configuration with
  `cf κ = ω` or `cf κ` weakly compact. Before, that configuration allowed every singular `κ`.
* **Corollary F (`r = 2`):** new cases with two singular targets. In particular, NSU holds
  for every `λ` when `γ = 2` and both targets equal the same singular cardinal.

Everything else in this file is known or an easy combination of known results. It is included
so that the whole case analysis can be checked in one place.

## 0. Conventions and the problem

* Cardinals are initial ordinals. `[S]^r` is the set of `r`-element subsets of `S`.
* `μ → (κ_α)^r_{α<γ}` means: for every `f : [S]^r → γ` with `|S| = μ` there are `α < γ`
  and `H ⊆ S` with `|H| = κ_α` and `f''[H]^r ⊆ {α}`. Such an `H` is *`α`-homogeneous*.
  `↛` is the negation. A colouring with no `α`-homogeneous set of size `κ_α` for every `α`
  *witnesses* `μ ↛ (κ_α)^r_{α<γ}`. The notation `(κ, (n)_μ)` means one target `κ` and `μ`
  further targets equal to `n`.
* Monotonicity (used silently) [demostrado, trivial]:
  - if `μ' ≤ μ` and `μ ↛ (κ_α)^r`, then `μ' ↛ (κ_α)^r`;
  - enlarging targets or adding unused colours preserves `↛`;
  - a colouring may be composed with an injection `σ` of colour sets, provided the colour
    `σ(α)` gets a target `≥ κ_α` (the targets move with the colours, as in Lemma 2).
* **NSU(λ, r, κ̄)** abbreviates: *if `λ ↛ (κ_α)^r_{α<γ}` then
  `2^λ ↛ (κ_α+1)^{r+1}_{α<γ}`* (cardinal addition, so `κ+1 = κ` for infinite `κ`).
  Problem #1167, as formalised in `erdos_1167` (Formal Conjectures), asks whether NSU holds
  for all `2 ≤ r < ω`, infinite `λ`, `γ ≥ 2` and `κ_α > r`. NSU is its contrapositive.
  In EHMR84 (Definition 38.1 a), p. 234) "NSU for every `λ`" is called `ns(r+1, κ̄+1)`.
* Throughout, `F = {α : κ_α < ω}` is the set of *finite colours* and `n_α = κ_α` for
  `α ∈ F`. Since `κ_α > r`, every `n_α ≥ r+1`. "Target" means some `κ_α`.
* `2^{<κ} = sup_{ν<κ} 2^ν` (EHMR84 writes the weak power with an arc under `κ`; for infinite
  `κ` it equals `Σ_{ν<κ} 2^ν`). It is *attained* if `2^{<κ} = 2^ν` for some `ν < κ`.
* **Lexicographic order.** For a well-ordered set `D`, `2^D` is the set of `x : D → {0,1}`.
  For `x ≠ y`, `δ(x,y) = min{d : x(d) ≠ y(d)}`, and `x <_lex y` iff `x(δ(x,y)) = 0`.
  - **Fact L** [demostrado; = EHR65 11.6(ii)]. If `x <_lex y <_lex z`, then
    `δ(x,y) ≠ δ(y,z)` and `δ(x,z) = min(δ(x,y), δ(y,z))`. The same holds if
    `x >_lex y >_lex z`.
  - *Proof.* If `δ(x,y) = δ(y,z) = d`, then `x(d) = 0`, `y(d) = 1` and `y(d) = 0`, which is
    impossible. With `m = min(δ(x,y),δ(y,z))`, `x` and `z` agree below `m`. If
    `m = δ(x,y) < δ(y,z)`, then `z(m) = y(m) = 1 ≠ x(m)`. The other case is symmetric. The
    decreasing case is the increasing one read backwards. ∎
  - **Fact M** [demostrado from Fact L]. Let `x_1 <_lex x_2 <_lex x_3 <_lex x_4` and
    `e_j = δ(x_j, x_{j+1})`. For a lex-increasing triple `u <_lex v <_lex w` call
    `(δ(u,v), δ(v,w))` its *δ-pair*. If `e_1 < e_2 < e_3`, the four triples have δ-pairs
    `(e_1,e_2), (e_2,e_3), (e_1,e_2), (e_1,e_3)` (for `{x_1,x_2,x_3}`, `{x_2,x_3,x_4}`,
    `{x_1,x_2,x_4}`, `{x_1,x_3,x_4}`). If `e_1 > e_2 > e_3`, they are
    `(e_1,e_2), (e_2,e_3), (e_1,e_3), (e_2,e_3)`. In both cases each of the three pairs from
    `{e_1,e_2,e_3}` occurs. *Proof.* `δ(x_2,x_4) = min(e_2,e_3)` and
    `δ(x_1,x_3) = min(e_1,e_2)` by Fact L. ∎

### Cited results

* **(C1)** [citado: EHR65, Theorem 11, p. 124; = EHMR84 Lemma 24.1 (6), p. 132] For every
  infinite `a` and `3 ≤ s < ω`: `2^a ↛ (a^+, s+1)^s`.
* **(C2)** [citado: Erdős–Dushnik–Miller 1941] For every infinite cardinal `ν`:
  `ν → (ν, ω)^2`.
* **(C3)** [citado: Ramsey 1930] For `r, k < ω`, every `k`-colouring of `[ω]^r` has an
  infinite homogeneous set.
* **(C4)** [citado: EHMR84, Lemma 24.1 (Negative Stepping-up Lemma), p. 132]. Verbatim: *"Let
  r≥3 be an integer, let κ, τ>0 and λ_ξ≥r (ξ<τ) be cardinals, and assume that
  `κ↛(λ_ξ)^{r−1}_{ξ<τ}`. Then we have `2^κ↛(λ_ξ+1)^r_{ξ<τ}` provided at least one of the
  conditions a), b), c), d) or e) holds: a) τ≥2, κ, λ_0, λ_1≥ω and λ_0 is regular; b) τ≥2,
  κ, λ_0≥ω, λ_0 is regular, and r≥4; c) τ≥2, κ, λ_0, λ_1≥ω and r≥4; d) τ≥2, κ, λ_0≥ω and
  r≥5; e) κ≥ω and λ_ξ<ω for all ξ<τ."* Their `r` is our `r+1`, their `κ, λ_ξ, τ` are our
  `λ, κ_α, γ`. So NSU holds when: (a) two targets are infinite and one of them is regular;
  (b) `r ≥ 3` and some infinite target is regular; (c) `r ≥ 3` and two targets are
  infinite; (d) `r ≥ 4` and some target is infinite; (e) all targets are finite. These are
  the five cases listed on erdosproblems.com/1167.
* **(C5)** [citado: EHR65, Lemma 5E, p. 127; = the clause "(4) provided λ_0≥ω is regular" of
  EHMR84 Lemma 24.1] Let `a ≥ ℵ_0` and let `(b_ν)_{ν<m}` be cardinals, at least one of them
  infinite and regular. If `a ↛ (b_ν)^2_{ν<m}`, then `2^a ↛ (4, (b_ν+1)_{ν<m})^3`. The new
  colour has target 4.
* **(C6)** [citado: EHR65, Lemma 5B, p. 125; = (C4) b)] Let `s ≥ 4`, `a ≥ ℵ_0`, `m ≥ 2`, and
  let some `b_ν` be infinite and regular. If `a ↛ (b_ν)^{s−1}_{ν<m}`, then
  `2^a ↛ (b_ν+1)^s_{ν<m}`.
* **(C7)** [citado: EHR65, Lemma 5D, p. 126; = clause (3) of EHMR84 Lemma 24.1] Let `s ≥ 4`,
  `a ≥ ℵ_0`, and `c_s = 2^{s−1}+2^{s−2}−4`. If `a ↛ (b_ν)^{s−1}_{ν<m}`, then
  `2^a ↛ ((s+1)_{c_s}, (b_ν+1)_{ν<m})^s`. For `s = 4`, `c_4 = 8`. No condition on the `b_ν`.
* **(C8)** [citado: EHR65 §13, pp. 118–124; statements 13.6 and 13.7 on pp. 120–121].
  Setting:
  - `V = 2^D` with `D = ω_α` an infinite initial ordinal (EHR65's `V(α)`; we only use
    `D = κ` and `D = λ`), and `≺` a well-ordering of `V`;
  - for `x ≺ y`, `η(x,y) = 0` if `x <_lex y` and `1` otherwise;
  - for `A = {x_0 ≺ … ≺ x_{s−1}}`, `η(A) = (η(x_0,x_1), …, η(x_{s−2},x_{s−1}))`;
  - `K_{t…t}` is the set of `A` with `η(A)` constant `t`, and `K = K_{0…0} ∪ K_{1…1}`;
  - `K_{010}` (for `s = 4`) is the set of `A` with `η(A) = (0,1,0)`; so
    `K_{010} ∩ K = ∅`.

  If `|X| ≥ s` and `[X]^s ⊆ K_{t…t}`, the `≺`-enumeration of `X` is lex-increasing
  (`t = 0`) or lex-decreasing (`t = 1`), by transitivity.
  - **13.6(a)(ii)**: if `s ≥ 4`, `|X| ≥ s+1` and `[X]^s ⊆ K_{010} ∪ K`, then
    `[X]^s ⊆ K_{t…t}` for some `t`.
  - **13.7(c)**: if `s ≥ 4`, `|X| = b ≥ ℵ_0` and `[X]^s ∩ K_{010} = ∅`, then there are
    `X' ⊆ X` with `|X'| = b` and `t < 2` such that `[X']^s ⊆ K_{t…t}`. (No regularity of
    `b` is needed; regularity enters only in 13.8.)
* **(C9)** [citado: Erdős–Rado 1956] For infinite `μ`: `(2^μ)^+ → (μ^+)^2_μ`.
* **(C10)** [citado: EHMR84, Corollary 25.7, p. 144] *"Let κ≥ω and 2^ρ≥cf(κ). Then
  2^κ↛(κ,(4)_ρ)^3."*
* **(C11)** [citado: EHMR84, Theorem 20.2, p. 110, attributed there to Erdős–Hajnal–Rado
  1965] *"Assume κ is a singular cardinal such that 2^κ = κ^+. Then
  κ^+ ↛ ((κ^+ over κ), (3)_{cf(κ)})^2"*. The bipartite symbol implies the ordinary relation
  `κ^+ ↛ (κ^+, (3)_{cf κ})^2`. For `κ = ℵ_ω` under GCH this is
  `ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_{ℵ_0})^2`, relation (15) on p. 144 of EHMR84 ("by Theorem 20.2").
  (EHR65 Theorem 10, p. 117, is the case `cf κ > ℵ_0` only.)
* **(C12)** [citado: Hausdorff's formula; e.g. Jech, *Set Theory* (2003), Ch. 5] For
  `n < ω`: `ℵ_{n+1}^{ℵ_0} = ℵ_{n+1} · ℵ_n^{ℵ_0}`; hence `ℵ_n^{ℵ_0} = ℵ_n · 2^{ℵ_0}`.
* **(C13)** [citado: EHMR84, Theorem 25.1, p. 138] *"Let κ, λ≥ω and τ≥2 be cardinals, and
  let r≥2 be an integer. Assume that κ↛(λ)^r_τ. Then κ↛(λ,(r+2)_{τ−1})^{r+1} (2) and,
  moreover κ↛(λ,τ+r)^{r+1} (3) provided τ<ω, and κ↛(λ,r+3)^{r+2} (4) provided τ<λ."*
  It is not used as a proof step: Theorem C(ii) reproves case (3) with `τ = 2`, `r = 3`,
  and (4) is cited only in the status of Theorem 6.
* **(C14)** [citado: EHMR84, Lemma 40.5, p. 249; hypothesis (1) on p. 244; iterated
  logarithms on p. 234] Notation: `L_3(μ) = min{ρ : 2^ρ ≥ μ}`, `L^0 = κ`,
  `L^{i+1} = L_3(L^i)`. Here `κ` is the book's base cardinal; in Theorem 9, step 11, the base
  is our `K`. Verbatim: *"Assume (1) [κ≥ω, r≥3, ϑ≥2, and λ_ξ>r for every ξ<ϑ].
  Write L^i = L_3^i(κ) for any integer i. Assume, further, that 2^{<L^{r−2}} = L^{r−3} and
  L^{r−2}↛(L^{r−2})^2_2 (12). Suppose that λ_0 ≥ L^{r−2}. Then κ↛(λ_ξ)^r_{ξ<ϑ} (13) holds
  provided at least one of the following conditions is satisfied: (i) λ_1≥r+2; (ii)
  L^{r−2}=L^{r−3}; (iii) cf(L^{r−2})=L^{r−2}; (iv) r=3 and
  cf(L^{r−2})↛(cf(L^{r−2}))^2_2; (v) ϑ≥3."*
* **(C15)** [citado: EHMR84, Theorem 29.6, p. 172, attributed to Erdős–Tarski 1961,
  Hanf 1964, Hajnal 1964] For `κ` inaccessible or `κ = ω`, the following (among others) are
  equivalent: "(iii) There is an ordered set `⟨A, ≺⟩` such that `|A| = κ` and `κ, κ* ≰
  tp⟨A, ≺⟩`" (no subset of order type `κ` or `κ*`), and *(iv) κ ↛ (κ)^2_2* (the book
  prints this item as "(vi)", a misprint for (iv)). The proof of (ii)⇒(iii), due to Hanf,
  builds the ordered set from a `κ`-Aronszajn tree (pp. 174–175).
* **(C16)** [citado: EHMR84, Corollary 21.3, p. 115] *"Assume κ≥ω. Then κ↛(κ, cf(κ)^+)^2
  (7) is established by an ordered set."*
* **(C17)** [citado: Shelah; stated in EHMR84 on p. 117 after Corollary 21.5 and proved there
  as Corollary 27.4] *"if 2^{<κ}>κ and κ is singular, 2^ρ<2^{<κ} for every ρ<κ, and
  cf(κ)→(cf(κ))^2_2, then 2^{<κ}→(κ)^2_2."*

Context only (not used as proof steps):
* EHMR84 Corollary 25.4, p. 141: *"Assume κ≥ω. Then any of the conditions (i)
  2^{<κ}=2^ρ for some ρ<κ, (ii) 2^{<κ}=κ>cf(κ), (iii) cf(κ)↛(cf(κ))^2_2 ensures that
  2^{<κ}↛(κ,4)^3 holds."*
* EHMR84 Corollary 25.5, p. 141: *"Let κ≥ω be such that κ↛(κ)^2_2. Then
  2^{<κ}↛(κ,4,4)^3, 2^{<κ}↛(κ,5)^3, and, furthermore, 2^{<κ}↛(κ,r+1)^r for any r≥4."*
* EHMR84 Definition 19.5, p. 107: an ordered set `⟨A, ≺⟩` with `|A| = κ` *establishes*
  `κ ↛ (ν_0, ν_1)^2` if no subset has order type `ν_0` and none has order type `ν_1*`
  (Sierpiński partition: colour `{x,y}` by whether `≺` agrees with a fixed well-ordering).
* EHMR84 Theorem 21.1, pp. 114–115: ordered sums of such ordered sets again establish the
  corresponding relations (used for the status of Lemma B).

## 1. Basic reductions

**Proposition 1 (size obstruction; literal reading)** [demostrado from C1; classical].
Let `2 ≤ r < ω`, `λ ≥ ℵ_0`, `γ ≥ 2`, and `κ_α > r` for all `α`. If `κ_{α_0} > λ` for some
`α_0`, then `2^λ ↛ (κ_α+1)^{r+1}_{α<γ}`. So the hypothesis of #1167 fails, the implication
holds vacuously, and NSU(λ, r, κ̄) holds.

*Proof.*
1. (C1) with `a = λ` and `s = r+1 ≥ 3` gives `G : [2^λ]^{r+1} → 2` with no 0-homogeneous
   set of size `λ^+` and no 1-homogeneous set of size `r+2`.
2. Pick `β ≠ α_0`. Colour by `α_0` where `G = 0` and by `β` where `G = 1`.
3. An `α_0`-homogeneous set of size `κ_{α_0}+1 ≥ λ^+` would contain a 0-homogeneous set of
   size `λ^+`.
4. A `β`-homogeneous set of size `κ_β+1 ≥ r+2` would contain a 1-homogeneous set of size
   `r+2`. ∎

So in #1167 one may assume `κ_α ≤ λ` for all `α`. This answers the "literal reading" (size
obstruction) question. It is classical.

**Lemma 2 (Hilbert hotel)** [demostrado]. Let `F' ⊆ F` be infinite and `0 < c < ω`. If
`λ ↛ (κ_α)^r_{α<γ}`, there are distinct `β_0,…,β_{c−1} ∈ F'` such that
`λ ↛ (κ_α)^r_{α ∈ γ∖{β_0,…,β_{c−1}}}`.

*Proof.*
1. `F'` is infinite and `n` takes values in `ω`. So there is an injective sequence
   `(α_i)_{i<ω}` in `F'` with `n_{α_i} ≤ n_{α_{i+1}}`: take a constant subsequence if some
   value is taken infinitely often, otherwise a subsequence with increasing values.
2. Let `g` witness `λ ↛ (κ_α)^r`. Define the injection `σ : γ → γ` by
   `σ(α_i) = α_{i+c}` and `σ(α) = α` otherwise. Put `f = σ∘g`.
3. An `f`-homogeneous set of colour `σ(α)` is `g`-homogeneous of colour `α`, so it has size
   `< κ_α ≤ κ_{σ(α)}`.
4. `f` never uses `α_0,…,α_{c−1}`. Take `β_i = α_i`. ∎

**Lemma 3 (well-ordered sets in the lexicographic order)** [demostrado; classical, cf.
EHR65 11.5(i)]. If `D` is well-ordered and `X ⊆ 2^D` is well-ordered or conversely
well-ordered by `<_lex`, then `|X| ≤ max(|D|, ℵ_0)`.

*Proof.*
1. The map `x ↦ 1−x` reverses `<_lex`, so assume `X` is well-ordered, enumerated
   increasingly as `(x_ξ)_{ξ<ρ}`. Induct on the order type of `D`; `D = ∅` is trivial.
2. For `ξ+1 < ρ` put `d_ξ = δ(x_ξ, x_{ξ+1})`, and `X_d = {x_ξ : ξ+1<ρ, d_ξ = d}`.
3. Claim: `x ↦ x↾D_{<d}` is injective and order-preserving on `X_d`, where
   `D_{<d} = {e ∈ D : e < d}`.
4. Let `x_ξ, x_η ∈ X_d` with `ξ < η`, and suppose `x_ξ↾D_{<d} = x_η↾D_{<d}`.
   - Then `x_{ξ+1}↾D_{<d} = x_ξ↾D_{<d}`, `x_{ξ+1}(d) = 1` and `x_η(d) = 0`.
   - If `ξ+1 = η`, this is a contradiction.
   - If `ξ+1 < η`, then `x_{ξ+1} >_lex x_η`, contradicting `ξ+1 < η`.
5. So the restrictions differ. Since `x_ξ <_lex x_η`, their first difference lies in
   `D_{<d}`, and the restrictions are in the same order. This proves the claim.
6. By induction, `|X_d| ≤ max(|D_{<d}|, ℵ_0)`. Hence
   `|X| ≤ 1 + Σ_{d∈D} |X_d| ≤ max(|D|, ℵ_0)`. ∎

**Corollary 3A (Sierpiński colouring)** [demostrado from Lemma 3; known: EHMR84 relation
(19.14), p. 108, after Sierpiński]. For infinite
`ν`: `2^ν ↛ (ν^+)^2_2`. *Proof.* Fix a well-ordering `≺` of `2^ν` and colour `{x ≺ y}` by
`η(x,y)`. A homogeneous set is, in its `≺`-enumeration, lex-increasing or lex-decreasing, so
it is lex-well-ordered or conversely well-ordered and has size `≤ ν` by Lemma 3. ∎

**Lemma 4 (few finite colours)** [demostrado from C2, C3; classical].
(a) If `γ` is finite and all targets are finite, then `λ → (κ_α)^r_{α<γ}` for every
`r < ω`. (b) If `r = 2`, exactly one target `κ_{α_0}` is infinite, `κ_{α_0} ≤ λ` and `F` is
finite, then `λ → (κ_α)^2_{α<γ}`. In both cases the hypothesis of NSU fails.

*Proof.* (a) is (C3). (b) Let `f : [λ]^2 → γ`. By (C2) applied to "`f = α_0`" versus
"`f ≠ α_0`", either there is an `α_0`-homogeneous set of size `λ ≥ κ_{α_0}`, or there is an
infinite `H` with `f''[H]^2 ⊆ F`. In the second case (C3) gives an infinite `f`-homogeneous
`H' ⊆ H` of some colour `β ∈ F`, which contains one of size `n_β`. ∎

## 2. Order stepping-up (new)

**Nodes and the in-order.** Let `λ` be an infinite cardinal.
* A *node* is a function `t : α → 2` with `α < λ`; its length is `|t| = α`. For nodes `t, u`,
  `t ⊑ u` means `u↾|t| = t`, and `t ⊏ u` means `t ⊑ u` and `t ≠ u`. For `x ∈ 2^λ`, `t ⊏ x`
  means `x↾|t| = t`. `t⌢i` is `t` followed by `i ∈ {0,1}`. Two nodes are *comparable* if one
  extends the other.
* For `x ≠ y` in `2^λ` put `x ∧ y = x↾δ(x,y)`, a node of length `δ(x,y)`. By definition of
  `<_lex`: if `x <_lex y`, then `(x∧y)⌢0 ⊏ x` and `(x∧y)⌢1 ⊏ y`; and if `t⌢0 ⊏ x` and
  `t⌢1 ⊏ y`, then `x <_lex y` and `x ∧ y = t`.
* **In-order.** For distinct nodes `s, s'` put `s <_in s'` iff one of the following holds:
  - `s ⊏ s'` and `s'(|s|) = 1` ("`s'` lies right of `s`");
  - `s' ⊏ s` and `s(|s'|) = 0` ("`s` lies left of `s'`");
  - `s, s'` are incomparable and `s(d) = 0`, where `d` is the least place with
    `s(d) ≠ s'(d)`.

  This is a linear order. Indeed, `s <_in s'` iff the sequence `s⌢⟨½⟩` precedes `s'⌢⟨½⟩` at
  their first difference, as sequences over `0 < ½ < 1`. Neither of these two sequences is an
  initial segment of the other, so the first difference exists.
* **Fact N** [demostrado, immediate]. If `s, s'` are incomparable nodes with `s <_in s'`,
  `s ⊏ x` and `s' ⊏ y`, then `x <_lex y`: they first differ at `d`, where `x(d) = 0` and
  `y(d) = 1`.

**Theorem A (order stepping-up)** [demostrado from Fact L and Fact N]. Let `λ, κ_0, κ_1` be
infinite cardinals. Suppose some linear order `(L, <_L)` with `|L| ≥ λ` has no well-ordered
subset of size `κ_0` and no conversely well-ordered subset of size `κ_1`. Then
`2^λ ↛ (κ_0, κ_1)^3`.

*Status.* **New here.**
* In the language of EHMR84 (Definition 19.5) the hypothesis says that some ordered set
  establishes `λ ↛ (κ_0, κ_1)^2`. So Theorem A reads: *a negative relation for pairs that is
  established by an ordered set steps up to triples, with no regularity assumption.*
* The general Negative Stepping-up Lemma (C4) a) needs a regular infinite target. Prop. 15
  shows why the usual colouring fails for singular targets. Theorem A avoids this by using
  the order structure, which is transitive.
* EHMR84 has no stepping-up statement for relations established by ordered sets. If it had
  one, Problems 40.4 and 40.6(ii) would follow at once, as Corollary D shows.
  - Its Section 37 (*Sierpiński partitions*, pp. 229–232) studies exactly this hypothesis
    (the negation of its relation `κ →^S (ρ, σ)^2`, Definition 37.2), but only for pairs.
  - For triples with singular targets it reaches such relations only with extra colours:
    Corollary 25.9 (p. 145) gives `2^{2^{<κ}} ↛ (κ, κ, (4)_ρ)^3` by "pseudo stepping-up".
  - The Negative Stepping Up Lemma in Hajnal–Larson [HL10] (Theorem 2.11) also needs a
    regular infinite target when it steps up pairs with infinite targets (its condition 1).

*Proof.*
1. **Colouring.**
   - Fix an injection `ψ : λ → L` and a well-ordering `≺` of `V = 2^λ`.
   - Let `A ∈ [V]^3` have lex-enumeration `u <_lex v <_lex w`. Put `e_1(A) = δ(u,v)` and
     `e_2(A) = δ(v,w)`; they are distinct by Fact L. Put `g(A) = 0` if
     `ψ(e_1(A)) <_L ψ(e_2(A))`, and `g(A) = 1` otherwise.
   - Let `a_0 ≺ a_1 ≺ a_2` be the `≺`-enumeration of `A`. Define `χ(A)`:
     - `χ(A) = 1` if `a_1` is the lex-largest of the three (a *peak*);
     - `χ(A) = 0` if `a_1` is the lex-smallest (a *valley*);
     - `χ(A) = g(A)` if `a_0 <_lex a_1 <_lex a_2`;
     - `χ(A) = 1 − g(A)` if `a_0 >_lex a_1 >_lex a_2`.
   - Exactly one case applies. Suppose `H ⊆ V` is `i`-homogeneous with `|H| = κ_i`. We
     derive a contradiction.
2. **A monotone subset.** No 3-subset of `H` is a peak if `i = 0`, and none is a valley if
   `i = 1`.
   - *`i = 0`.* Let `H_1` be the set of `y ∈ H` such that `x <_lex y` for some `x ∈ H` with
     `x ≺ y`, and let `H_0 = H ∖ H_1`.
     - Let `y ∈ H_1` with witness `x`, and let `y ≺ z ∈ H`. Then `y <_lex z`, since
       otherwise `{x,y,z}` is a peak. So `z ∈ H_1` (with witness `y`), and `≺` agrees with
       `<_lex` on `H_1`.
     - For `x ≺ y` in `H_0`, the definition of `H_0` gives `x >_lex y`. So `≺` is opposite
       to `<_lex` on `H_0`.
   - *`i = 1`.* Use the same argument with `<_lex` reversed and "valley" for "peak". The
     result is a decomposition `H = H_0 ∪ H_1` where `≺` agrees with `<_lex` on one part
     and is opposite to it on the other.
   - As `κ_i` is infinite, one part `X` has `|X| = κ_i`. Call it *case (inc)* if `≺`
     agrees with `<_lex` on `X`, and *case (dec)* otherwise.
     - In case (inc), `X` is well-ordered by `<_lex`; in case (dec), it is conversely
       well-ordered.
     - Every `A ∈ [X]^3` has a monotone `≺`-enumeration, so `g` is constant on `[X]^3`.
       Its value is `c = i` in case (inc) and `c = 1 − i` in case (dec).
3. **The splitting tree.** Let `T = {x ∧ y : x ≠ y ∈ X}`.
   - For `t ∈ T`, both `t⌢0` and `t⌢1` are initial segments of elements of `X`. Put
     `Ψ(t) = ψ(|t|)`.
   - **Claim 3.** Let `s, s' ∈ T` with `s <_in s'`. If `c = 0` then
     `Ψ(s) <_L Ψ(s')`, and if `c = 1` then `Ψ(s) >_L Ψ(s')`.
   - *(a) Comparable nodes.* Let `t ⊏ u` be in `T`.
     - Take `y, z ∈ X` with `u⌢0 ⊏ y` and `u⌢1 ⊏ z`. Let `j = u(|t|)`, and take `x ∈ X`
       with `t⌢(1−j) ⊏ x`. Then `x ∉ {y, z}`.
     - If `j = 1` (`u` right of `t`, so `t <_in u`): `x <_lex y <_lex z`, with
       `e_1 = |t|` and `e_2 = |u|`. So `g({x,y,z}) = c` says `Ψ(t) <_L Ψ(u)` if `c = 0`,
       and `Ψ(t) >_L Ψ(u)` if `c = 1`.
     - If `j = 0` (`u` left of `t`, so `u <_in t`): `y <_lex z <_lex x`, with
       `e_1 = |u|` and `e_2 = |t|`. So `g = c` says `Ψ(u) <_L Ψ(t)` if `c = 0`, and
       `Ψ(u) >_L Ψ(t)` if `c = 1`.
     - In both cases the claim holds for the pair `{t, u}`.
   - *(b) Incomparable nodes.* Let `s, s' ∈ T` be incomparable with `s <_in s'`.
     - Let `d` be the least place where they differ and `m = s↾d`. Take `x, x' ∈ X` with
       `s ⊏ x` and `s' ⊏ x'`. Then `x ∧ x' = m`, so `m ∈ T`.
     - Since `s(d) = 0` and `s'(d) = 1`, we have `s <_in m <_in s'`, and `m` is comparable
       with both. Apply (a) twice. ∎ (Claim 3)
   - In particular `Ψ` is injective on `T`.
4. **`T` is well-ordered or conversely well-ordered by `<_in`.**
   - *Case (inc).* Put `φ(t) = min_lex {x ∈ X : t⌢1 ⊏ x}`. Let `s <_in s'`; we show
     `φ(s) <_lex φ(s')`.
     - If `s ⊏ s'` with `s⌢1 ⊑ s'`: take `x ∈ X` with `s'⌢0 ⊏ x`. Then `s⌢1 ⊏ x`, so
       `φ(s) ≤_lex x <_lex φ(s')`.
     - If `s' ⊏ s` with `s'⌢0 ⊑ s`: `s'⌢0 ⊏ φ(s)` and `s'⌢1 ⊏ φ(s')`.
     - If `s, s'` are incomparable: Fact N.
   - *Case (dec).* Put `φ(t) = max_lex {x ∈ X : t⌢0 ⊏ x}`. Let `s <_in s'`; again
     `φ(s) <_lex φ(s')`.
     - If `s ⊏ s'` with `s⌢1 ⊑ s'`: `s⌢0 ⊏ φ(s)` and `s⌢1 ⊏ φ(s')`.
     - If `s' ⊏ s` with `s'⌢0 ⊑ s`: take `x ∈ X` with `s⌢1 ⊏ x`. Then `s'⌢0 ⊏ x`, so
       `φ(s) <_lex x ≤_lex φ(s')`.
     - If `s, s'` are incomparable: Fact N.
   - So `φ` embeds `(T, <_in)` into `(X, <_lex)`. Hence `T` is well-ordered by `<_in` in
     case (inc) and conversely well-ordered in case (dec).
5. **`|X| ≤ |T| + 1`.**
   - In case (inc), send each `x ∈ X` other than the lex-largest to `x ∧ x^+`, where `x^+`
     is its lex-successor in `X`. This map is injective. Suppose
     `x ∧ x^+ = y ∧ y^+ = t` with `x <_lex y`. Then `t⌢0 ⊏ y` and `t⌢1 ⊏ x^+`, so
     `x <_lex y <_lex x^+`, contrary to the choice of `x^+` as the lex-successor of `x`.
   - In case (dec), use `x ↦ x^- ∧ x`, where `x^-` is the lex-predecessor of `x` in `X`. It
     exists for every `x` other than the least, since `X` is conversely well-ordered.
     Injectivity is symmetric.
   - As `κ_i` is infinite, `|T| ≥ κ_i`.
6. **Conclusion.** By Claim 3 and step 4:
   - `i = 0`:
     - (inc): `c = 0`, `T` is well-ordered and `Ψ` is increasing;
     - (dec): `c = 1`, `T` is conversely well-ordered and `Ψ` is decreasing.

     Either way `Ψ[T]` is a well-ordered subset of `L`.
   - `i = 1`:
     - (inc): `c = 1`, `T` is well-ordered and `Ψ` is decreasing;
     - (dec): `c = 0`, `T` is conversely well-ordered and `Ψ` is increasing.

     Either way `Ψ[T]` is conversely well-ordered.
   - `|Ψ[T]| = |T| ≥ κ_i`. So `L` has a well-ordered subset of size `κ_0` (if `i = 0`) or a
     conversely well-ordered subset of size `κ_1` (if `i = 1`), a contradiction. ∎

*Computer check* (a sanity check, not part of the proof). `checks/zfc_results_theorem_a.py`
replays steps 2–6 on finite analogues: strings of length `n ≤ 7`, a random ordering in place
of `≺`, and a random `ψ`.
* For each `χ`-homogeneous set it checks:
  - the split into two monotone parts and the predicted constant value of `g`;
  - Claim 3, the embedding `φ`, and `|X| = |T| + 1`;
  - that `Ψ∘φ^{-1}` is increasing (`i = 0`) or decreasing (`i = 1`) in the ordering.
* Runs:
  - 11,600 random homogeneous sets of sizes 3–11;
  - with `--exhaustive`, all 18,480,192 homogeneous sets for `n = 3` (every ordering of
    the 8 strings, every `ψ`).
* No assertion failed.

**Lemma B (orders without long well-ordered subsets).** For a regular infinite cardinal `θ`
let **(S_θ)** be: *the set `θ` carries a linear order with no well-ordered and no conversely
well-ordered subset of size `θ`*.
* (a) [demostrado from Lemma 3 and C15] For regular `θ`: (S_θ) holds iff
  `θ ↛ (θ)^2_2`. If `θ ≤ 2^ρ` for some cardinal `ρ < θ`, then (S_θ) holds without (C15).
  This covers every successor cardinal and, more generally, every `θ` that is not a strong
  limit.
* (b) [demostrado from Lemma 3] Let `κ` be singular with `θ = cf κ` and (S_θ). Then some
  linear order `L_κ` with `|L_κ| = 2^{<κ}` has no well-ordered and no conversely
  well-ordered subset of size `κ`.

*Status.* Known in substance. (a) combines EHMR84 Lemma 19.4 and (19.14) with Theorem 29.6.
(b) is the ordered-set clause of EHMR84 Theorem 21.1 applied as in Corollary 21.4. Proofs are
included for completeness.

*Proof.*
1. **(a), first direction.** Given such an order `<_Θ` on `θ`, colour `{a < b}` by `0` if
   `a <_Θ b` and by `1` otherwise. A homogeneous set of colour 0 (resp. 1) is well-ordered
   (resp. conversely well-ordered) by `<_Θ`, so it has size `< θ`. So `θ ↛ (θ)^2_2`.
2. **(a), converse.** Suppose `θ ↛ (θ)^2_2`. Then `θ ≠ ω` by (C3).
   - If `θ ≤ 2^ρ` for some `ρ < θ`, then `ρ` is infinite. Pull back `<_lex` along an
     injection `θ → 2^ρ`. By Lemma 3, well-ordered and conversely well-ordered subsets have
     size `≤ ρ < θ`.
   - Otherwise `θ` is an uncountable regular strong limit, i.e. inaccessible. Then (C15)
     (iv)⇒(iii) gives (S_θ): a subset of size `θ` that is well-ordered contains one of order
     type `θ`, and similarly for `θ*`.
   - A successor `θ = ν^+` satisfies `θ ≤ 2^ν`.
3. **(b).**
   - Fix a linear order `<_Θ` on `θ` as in (S_θ), and a strictly increasing sequence of
     infinite cardinals `(κ_j)_{j<θ}` cofinal in `κ`.
   - Let `L_κ = {(j, x) : j < θ, x ∈ 2^{κ_j}}`. Order it by `(j,x) < (j',x')` iff
     `j <_Θ j'`, or `j = j'` and `x <_lex x'`.
   - `|L_κ| = Σ_{j<θ} 2^{κ_j} = 2^{<κ}`, because every `ν < κ` lies below some `κ_j` and
     `θ < κ ≤ 2^{<κ}`.
   - Let `W ⊆ L_κ` be well-ordered, and let `J = {j : W` meets the `j`-th fibre`}`.
     - Choosing one element of `W` in each such fibre embeds `(J, <_Θ)` into `W`. So `J` is
       well-ordered by `<_Θ`, hence `|J| < θ`.
     - As `θ` is regular, `J ⊆ j_0` for some `j_0 < θ` (in the ordinal order).
     - Each fibre of `W` is a lex-well-ordered subset of `2^{κ_j}`, of size `≤ κ_j` by
       Lemma 3.
     - So `|W| ≤ |j_0| · κ_{j_0} < κ`.
   - The conversely well-ordered case is the same. ∎

**Theorem C (singular targets).** Let `κ` be a singular cardinal with
`cf κ ↛ (cf κ)^2_2`. This holds whenever `cf κ` is not a strong limit, e.g. `cf κ = ω_1`.
It fails exactly when `cf κ` is `ω` or weakly compact. Then for every cardinal
`λ ≤ 2^{<κ}`:
* (i) `2^λ ↛ (κ)^3_2`;
* (ii) `2^λ ↛ (κ, 5)^4`.

In particular `2^{2^{<κ}} ↛ (κ, κ)^3` and `2^{2^{<κ}} ↛ (κ, 5)^4`.

*Status.* **New here** (via Theorem A) only for `λ = 2^{<κ} > κ` with
`2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ` (which forces `2^{<κ}` not to be attained). These
are the hypotheses of EHMR84 Problems 40.4 and 40.6, written for a general `κ`. The other
values of `λ` were known:
* for `λ ≤ κ`, (i) follows from EHMR84 Corollary 21.3 (C16) and (C4) a);
* for `λ ≤ 2^ν` with `ν < κ`, it follows from Cor. 3A and (C4) a);
* if `2^λ ≤ 2^{2^ν}` for some infinite `ν < κ`, then (i) and (ii) follow from
  `2^{2^ν} ↛ (ν^+, ν^+)^3` (Cor. 3A and (C4) a)) and `2^{2^ν} ↛ (ν^+, 5)^4` ((C1) and (C6),
  as in Theorem 9, step 9), because `ν^+ < κ`. By Easton's theorem this can happen with
  `2^{<κ}` not attained, so "not attained" alone does not make the case new.

What EHMR84 has for the new case:
* (i) with extra colours: Corollary 25.9, p. 145, *"Let κ≥ω and 2^ρ≥cf(κ), and assume that
  2^σ<2^{<κ} for any cardinal σ<κ. Then 2^{2^{<κ}}↛(κ,κ,(4)_ρ)^3."* It is proved by
  "pseudo stepping-up" (Theorem 25.6). Just below, the book notes that for `ℵ_{ω_1}` the
  Negative Stepping-up Lemma 24.1 *"is not applicable here, and fails to confirm the
  expected relation"*. Theorem C(i) needs no extra colours; in exchange it needs
  `cf κ ↛ (cf κ)^2_2`.
* (i) with the weak power `2^{<2^{<κ}}` as base, under extra hypotheses (Lemma 40.7,
  p. 251);
* (i) with a third colour, e.g. `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1}, ℵ_{ω_1}, ℵ_0)^3` (Lemma 40.3
  (ix) c*, quoted on p. 246);
* `(κ,6)^4` and `(κ,5,5)^4` in place of (ii) (Lemma 40.5, listed on p. 251);
* the step from (i) to (ii): *"In fact, (7) implies (17) in view of (25.3) in Theorem 25.1"*
  (p. 251), where (7) and (17) are the two relations of Corollary D.

*Proof* [demostrado from Theorem A, Lemma B; part (ii) follows the proof of EHMR84 Theorem
25.1 (C13)].
1. **(i).** If `λ` is finite, then `2^λ < κ` and there is nothing to prove. Otherwise
   apply Theorem A with `L = L_κ` from Lemma B and `κ_0 = κ_1 = κ`.
2. **(ii).** Let `f : [2^λ]^3 → 2` witness (i). Colour a 4-set `x_0 < x_1 < x_2 < x_3` of
   ordinals below `2^λ` by `1` if `f(x_0,x_1,x_2) = 0` and `f(x_1,x_2,x_3) = 1`, and by `0`
   otherwise.
3. **No 1-homogeneous 5-set.** Let `x_0 < … < x_4` be 1-homogeneous. The 4-set
   `{x_0,…,x_3}` gives `f(x_1,x_2,x_3) = 1`, and `{x_1,…,x_4}` gives `f(x_1,x_2,x_3) = 0`.
4. **No 0-homogeneous `Y` of size `κ`.** Suppose `Y` is one; we may assume `Y` has order
   type `κ`.
   - `Y` is not `f`-1-homogeneous, so take `y_0 < y_1 < y_2` in `Y` with `f = 0`.
   - Suppose some `y_3 < y_4 < y_5` in `Y`, all above `y_2`, have `f = 1`. Put
     `a_j = f(y_j, y_{j+1}, y_{j+2})` for `j ≤ 3`. Since `a_0 = 0` and `a_3 = 1`, some `j`
     has `a_j = 0` and `a_{j+1} = 1`. Then `{y_j, …, y_{j+3}}` has colour 1, a
     contradiction.
   - So the tail `{y ∈ Y : y > y_2}`, which has size `κ`, is `f`-0-homogeneous. This
     contradicts (i). ∎

**Corollary D (EHMR84 Problems 40.4 and 40.6(ii))** [demostrado from Theorem C and Lemma
B(a), without (C15)]. In ZFC:
* `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1}, ℵ_{ω_1})^3`, relation (7) of Problem 40.4;
* `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1}, 5)^4`, relation (17) of Problem 40.6(ii).

*Proof.* `cf ℵ_{ω_1} = ω_1 ≤ 2^{ℵ_0}`, so Lemma B(a) applies with `ρ = ℵ_0`. Apply Theorem C
with `κ = ℵ_{ω_1}` and `λ = 2^{<ℵ_{ω_1}}`. ∎

*Status.* **New here.**
* EHMR84 asks both questions under the assumptions `2^{<ℵ_{ω_1}} > ℵ_{ω_1}` and
  `2^{2^{<ℵ_{ω_1}}} > 2^{2^{ℵ_α}}` for every `α < ω_1`. Problem 40.4 is on p. 245 and is
  presented as *"A typical problem that remains open"*. Problem 40.6 is on p. 251, under
  *"two typical problems that remain open"*.
* There it says that *"(17) remains an open problem despite the relation
  2^{<ℵ_{ω_1}}↛(ℵ_{ω_1},4)^3"*. Corollary D needs neither assumption.
* We found no later solution (RESEARCH.md §2). Neither problem has an entry on
  erdosproblems.com that we could find.

*Remarks* [citado + heurístico].
* **Weak power versus full power.** EHMR84 Lemma 40.7 (p. 251) *"answers a slightly simpler
  question than that asked in Problem 40.4"*. It proves the relation with the base
  `2^{<2^{<ℵ_{ω_1}}}`, the weak power of `2^{<ℵ_{ω_1}}`, and under the assumptions of the
  problem.
* **Why `cf κ` matters.** EHMR84 explains on p. 246 that the analogue of (7) for `ℵ_ω` is
  false under the analogous assumptions. Shelah's theorem (C17) gives
  `2^{<ℵ_ω} → (ℵ_ω, ℵ_ω)^2`, and from it the positive relation
  `2^{2^{<ℵ_ω}} → (ℵ_ω, ℵ_ω)^3` (8).
  - The book adds: *"The essential difference between (7) and (8) is that"* the relevant
    cofinality is `ℵ_0` in one case and `ℵ_1` in the other, *"and while ℵ_0→(ℵ_0)^2_2
    holds, we have ℵ_1↛(ℵ_1)^2_2"*.
  - Theorem C turns this difference into a proof. Its hypothesis `cf κ ↛ (cf κ)^2_2` is
    exactly what makes Shelah's (C17) inapplicable.
  - This is consistent with (C17). Under its hypotheses `2^{<κ} → (κ)^2_2`. A linear order
    of size `2^{<κ}` with no well-ordered and no conversely well-ordered subset of size `κ`
    would establish `2^{<κ} ↛ (κ, κ)^2` (EHMR84 Lemma 19.4). So the order that Theorem A
    needs does not exist there.
* **Effect on EHMR84 Theorem 41.1** (pp. 253–256, the book's summary for exponents
  `r ≥ 3`). This is our reading; it is not used below.
  - *(Exception 1)* "leads to Problem 40.4". It requires `cf L^{r−1} ↛ (cf L^{r−1})^2_2`,
    `cf L^{r−1} < L^{r−1} < L^{r−2}`, and `2^{<L^{r−1}} = L^{r−2}` (condition (++)). There
    the needed relation is `κ ↛ (L^{r−1}, L^{r−1})^r`.
    - Theorem C(i) gives `L^{r−3} ↛ (L^{r−1})^3_2`, because
      `L^{r−3} ≤ 2^{L^{r−2}} = 2^{2^{<L^{r−1}}}`.
    - For `r ≥ 4`, (C4) c) steps this up to `κ = L^0`.
  - *(Exception 2)* "leads to Problem 40.6". For `r ≥ 4` it needs
    `κ ↛ (L^{r−2}, r+1)^r`, with `L^{r−2}` singular and `2^{<L^{r−2}} = L^{r−3}`.
    - Theorem C(ii) gives `L^{r−4} ↛ (L^{r−2}, 5)^4` whenever
      `cf L^{r−2} ↛ (cf L^{r−2})^2_2`.
    - (C4) d) steps this up.
  - So, after Theorem C, Exception 1 disappears. Exception 2 then requires
    `cf L^{r−2} → (cf L^{r−2})^2_2` for every `r`, which the book already required for
    `r = 3`.

## 3. `r = 2` with a regular infinite target

**Theorem 5.** Let `r = 2`, `λ ≥ ℵ_0`, `γ ≥ 2`, and `κ_α > 2` for all `α`. If some
`κ_α` is infinite and regular, then NSU(λ, 2, κ̄) holds.

*Proof* [demostrado from Prop. 1, Lemmas 2 and 4, (C4) a) and (C5)].
1. If some `κ_α > λ`, apply Prop. 1. So let all `κ_α ≤ λ`, and let
   `I = {α : κ_α ≥ ℵ_0}`.
2. *`|I| ≥ 2`.* This is (C4) a), with the regular infinite target as `λ_0`.
3. *`I = {α_0}` and `F = γ∖{α_0}` finite.* Lemma 4(b): the hypothesis of NSU fails.
4. *`I = {α_0}` and `F` infinite.*
   - Lemma 2 with `c = 1` gives `β ∈ F` and a colouring `f` witnessing
     `λ ↛ (κ_α)^2_{α≠β}`.
   - (C5), with the infinite regular target `κ_{α_0}`, gives
     `G : [2^λ]^3 → {∗} ∪ (γ∖{β})`. It has no `∗`-homogeneous set of size 4 and no
     `α`-homogeneous set of size `κ_α+1`.
   - Recolour `∗` as `β`. A `β`-homogeneous set of size `n_β+1 ≥ 4` would be
     `∗`-homogeneous of size `≥ 4`. ∎

*Status.* **Known.**
* Step 2 is (C4) a).
* Step 4 is the last paragraph of Case 2 in the proof of EHMR84 Lemma 39.3 (p. 243): (24.4)
  (= C5) plus absorption of the extra colour.
* Step 3 is trivial.

## 4. Exponent 3 → 4 (`r = 3`)

**Theorem 6 (`2^κ ↛ (κ,5)^4` for singular `κ`, in ZFC).** For every singular cardinal `κ`:
`2^κ ↛ (κ, 5)^4`.

*Status.* **Known.** It follows in two lines from EHMR84:
* Corollary 19.8 (15), p. 109, gives `2^κ ↛ (κ)^2_{cf κ}`;
* Theorem 25.1 (4) (C13), with `r = 2` and `τ = cf κ < κ`, then gives the claim.

EHMR84 proves Corollary 25.5 by the same route (p. 142). The proof below is an independent
ZFC adaptation of EHR65 Theorem 13 (p. 128), whose only use of GCH (Case 2, p. 129) is
replaced by Lemma 3. Its colouring is EHR65's colouring (16). It is kept because it is short
and self-contained.

*Proof* [demostrado from C8, Fact L and Lemma 3].
1. **Setup.**
   - Let `θ = cf κ < κ` and fix a strictly increasing sequence `(τ_i)_{i<θ}` of infinite
     cardinals, cofinal in `κ`.
   - For `ν < κ` put `ℓ(ν) = min{i : |ν| < τ_i}`. It is non-decreasing in `ν`. For `ρ < θ`,
     `D_ρ = {ν < κ : ℓ(ν) ≤ ρ}` is an initial segment of `κ` contained in `τ_ρ`, so
     `|D_ρ| ≤ τ_ρ < κ`.
   - Let `V = 2^κ`, fix a well-ordering `≺` of `V`, and put `ℓ(x,y) = ℓ(δ(x,y))`.
   - For `A = {x_0 ≺ x_1 ≺ x_2 ≺ x_3}` put `ℓ_j(A) = ℓ(x_j, x_{j+1})` for `j < 3`.
   - Colour `A` with `1` if `A ∈ K_{010}`, or if `A ∈ K` and
     `ℓ_0(A) ≥ ℓ_1(A) < ℓ_2(A)`. Otherwise colour it `0`. Write `I_1, I_0` for the classes.
2. **No 1-homogeneous 5-set.** Let `[Z]^4 ⊆ I_1` with `|Z| = 5`.
   - `I_1 ⊆ K_{010} ∪ K`, so by 13.6(a)(ii) `[Z]^4 ⊆ K_{t…t} ⊆ K`. Every 4-subset is then
     in `I_1` by the second clause.
   - Write `Z = {z_0 ≺ … ≺ z_4}`. For `{z_0,…,z_3}`: `ℓ(z_1,z_2) < ℓ(z_2,z_3)`. For
     `{z_1,…,z_4}`: `ℓ(z_1,z_2) ≥ ℓ(z_2,z_3)`. Contradiction.
3. **No 0-homogeneous set of size `κ`.** Suppose `|X| = κ` and `[X]^4 ⊆ I_0`.
   - Then `[X]^4 ∩ K_{010} = ∅`. By 13.7(c) there is `X' ⊆ X` with `|X'| = κ` and
     `[X']^4 ⊆ K_{t…t}`.
   - Let `(x_ξ)_{ξ<κ}` enumerate the first `κ` elements of `X'` in the order `≺`. It is
     lex-monotone. Write `ℓ(ξ,η) = ℓ(x_ξ,x_η)` for `ξ < η`. By Fact L and monotonicity of
     `ℓ`, `ℓ(ξ,ζ) = min(ℓ(ξ,η), ℓ(η,ζ))` for `ξ<η<ζ`.
   - Every 4-subset lies in `K ∖ I_1`, so:

     (†) for all `ξ<η<ζ<ϖ<κ`: if `ℓ(ξ,η) ≥ ℓ(η,ζ)` then `ℓ(ζ,ϖ) ≤ ℓ(η,ζ)`.

   - *Case 1: `ℓ(ξ,η) < ℓ(η,ζ)` for all `ξ<η<ζ`.* Then `ℓ(ξ,ζ) = ℓ(ξ,η)`, so `ℓ(ξ,·)` is
     constant on `(ξ,κ)`; call the value `c(ξ)`. For `ξ < η`,
     `c(ξ) = ℓ(ξ,η) < ℓ(η,η+1) = c(η)`. So `c : κ → θ` is strictly increasing, which is
     impossible since `θ < κ`.
   - *Case 2: there are `ξ_0<η_0<ζ_0` with `ℓ(ξ_0,η_0) ≥ ℓ(η_0,ζ_0) =: ρ`.*
     - By (†), `ℓ(ζ_0,ζ) ≤ ρ` for every `ζ > ζ_0`.
     - For `ζ_0 < ζ < ϖ`, apply (†) to `(η_0,ζ_0,ζ,ϖ)`: since `ρ ≥ ℓ(ζ_0,ζ)`, we get
       `ℓ(ζ,ϖ) ≤ ℓ(ζ_0,ζ) ≤ ρ`.
     - So every `δ` between two elements of `T = {x_ζ : ζ_0 < ζ < κ}` lies in `D_ρ`. As
       `D_ρ` is an initial segment of `κ`, the map `x ↦ x↾D_ρ` is injective on `T` and
       preserves `<_lex`.
     - Its image is a lex-well-ordered or conversely well-ordered subset of `2^{D_ρ}` of
       size `κ`. Lemma 3 gives `κ ≤ max(|D_ρ|, ℵ_0) ≤ τ_ρ < κ`. Contradiction. ∎

**Proposition 7 (two infinite targets, `r = 3`).** Let `λ ≥ ℵ_0`, `γ ≥ 2`, `κ_α > 3`, and
suppose two targets `κ_{α_0}, κ_{α_1}` (`α_0 ≠ α_1`) are infinite. Then NSU(λ, 3, κ̄) holds.

*Status.* **Known**: this is (C4) c) for exponent 4 (EHMR84 Lemma 24.1 c)). The proof below is
included so that the `r = 3` case analysis can be checked from EHR65 §13 alone.

*Proof* [demostrado from C8 and Fact L].
1. **Colouring.** Let `f : [λ]^3 → γ` witness `λ ↛ (κ_α)^3`. Let `V = 2^λ`, `≺`, `η`, `K`,
   `K_{010}` be as in (C8) with `s = 4`. For `A = {x_0 ≺ x_1 ≺ x_2 ≺ x_3} ∈ K` put
   `d_j(A) = δ(x_j, x_{j+1})` (`j < 3`); consecutive ones differ by Fact L. Call `A ∈ K`
   *∧-shaped* if `d_0 < d_1 > d_2`, *∨-shaped* if `d_0 > d_1 < d_2`, and *monotone* if
   `d_0 < d_1 < d_2` or `d_0 > d_1 > d_2`; in the monotone case the three `d_j` are distinct.
   Define `χ : [V]^4 → γ` by:
   - `χ(A) = α_0` if `A ∉ K ∪ K_{010}`, or if `A ∈ K` is ∧-shaped;
   - `χ(A) = α_1` if `A ∈ K_{010}`, or if `A ∈ K` is ∨-shaped;
   - `χ(A) = f({d_0(A), d_1(A), d_2(A)})` if `A ∈ K` is monotone.
2. **Steps.** Let `X` have `[X]^4 ⊆ K_{t…t}`, enumerated in the order `≺` as
   `(x_ξ)_{ξ<ρ}`. It is lex-monotone; write `δ(ξ,η) = δ(x_ξ,x_η)`. By Fact L, for `ξ<η<ζ`
   the values `δ(ξ,η), δ(η,ζ)` differ and `δ(ξ,ζ)` is their minimum. Call `(ξ,η,ζ)` an
   *up-step* if `δ(ξ,η) < δ(η,ζ)` and a *down-step* otherwise. The 4-set `{ξ<η<ζ<ϖ}` is
   ∧-shaped iff `(ξ,η,ζ)` is up and `(η,ζ,ϖ)` is down; ∨-shaped iff down then up.
3. **Claim A (no ∨ ⇒ all up).** Let `ρ` be a limit ordinal. If no 4-subset of `X` is
   ∨-shaped, every triple is an up-step.
   - Suppose `(ξ,η,ζ)` is a down-step. Then `(η,ζ,ϖ)` is a down-step for every `ϖ > ζ`
     (otherwise `{ξ,η,ζ,ϖ}` is ∨-shaped).
   - Applying this repeatedly, `(ζ+n, ζ+n+1, ζ+n+2)` is a down-step for every `n < ω`
     (all these indices are `< ρ` because `ρ` is a limit). So
     `δ(ζ,ζ+1) > δ(ζ+1,ζ+2) > …` is an infinite descending sequence of ordinals.
4. **Claim B (no ∧ ⇒ a tail of up-steps).** Let `ρ` be a limit ordinal. If no 4-subset of
   `X` is ∧-shaped, there is `ζ_0 < ρ` such that every triple in `(ζ_0, ρ)` is an up-step.
   - If `(ξ,η,ζ)` is an up-step, then `(η,ζ,ϖ)` is an up-step for every `ϖ > ζ`.
     Applying this twice, `(ζ,ϖ,ϖ')` and then `(ϖ,ϖ',ϖ'')` are up-steps for all
     `ζ < ϖ < ϖ' < ϖ''`. So `ζ_0 = ζ` works.
   - An up-step exists: otherwise `δ(0,1) > δ(1,2) > δ(2,3) > …`.
5. **Claim C (up-steps give homogeneous sets of `f`).** If every triple of
   `(x_ξ)_{ξ<ρ}` is an up-step, then `δ(ξ,ζ) = δ(ξ,η)` for `ξ<η<ζ`; write `d_ξ` for this
   value. Then `d_ξ < d_η` for `ξ < η`, and for `ξ<η<ζ<ϖ` the 4-set `{x_ξ,x_η,x_ζ,x_ϖ}` is
   monotone with `(d_0,d_1,d_2) = (d_ξ,d_η,d_ζ)`. So if all these 4-sets have colour `α`
   and `ρ` is a limit, `{d_ξ : ξ < ρ}` is `f`-`α`-homogeneous of size `|ρ|`.
6. **Colour `α_0`.** Let `[X]^4 ⊆ χ^{-1}(α_0)` with `|X| = κ_{α_0}`. No 4-subset is in
   `K_{010}`, so 13.7(c) gives `X' ⊆ X` with `|X'| = κ_{α_0}` and `[X']^4 ⊆ K_{t…t}`. Take
   the first `κ_{α_0}` elements of `X'`. No 4-subset is ∨-shaped. Claims A and C give an
   `f`-`α_0`-homogeneous set of size `κ_{α_0}`. Contradiction.
7. **Colour `α_1`.** Let `[X]^4 ⊆ χ^{-1}(α_1)` with `|X| = κ_{α_1}`. Then
   `[X]^4 ⊆ K_{010} ∪ K`, so by 13.6(a)(ii) `[X]^4 ⊆ K_{t…t}`. Take the first `κ_{α_1}`
   elements. No 4-subset is ∧-shaped. Claims B and C give an `f`-`α_1`-homogeneous set of
   size `κ_{α_1}` (a tail of an infinite cardinal has the same size). Contradiction.
8. **Other colours `α`.** All 4-subsets of an `α`-homogeneous `X` are monotone sets in
   `K`, so `[X]^4 ⊆ K_{t…t}` by 13.6(a)(ii) once `|X| ≥ 5`.
   - If `κ_α` is infinite, take `|X| = κ_α` and argue as in step 6 (no ∨-shapes).
   - If `κ_α = n` is finite (`n ≥ 4`), take `X = {x_0 ≺ … ≺ x_n}`. Consecutive triples
     `(i,i+1,i+2)` are all up-steps or all down-steps, since a change would give a ∧- or
     ∨-shaped 4-set. Put `e_i = δ(x_i,x_{i+1})`.
     - All up: `δ(x_i,x_j) = e_i` for `i<j`, and for `i<j<k<l` the 4-set gives `f`-triple
       `{e_i,e_j,e_k}`.
     - All down: `δ(x_i,x_j) = e_{j−1}`, and the 4-set gives `{e_{j−1},e_{k−1},e_{l−1}}`.
     - Either way every 3-subset of `{e_0,…,e_{n−1}}` gets `f`-colour `α`. These are `n`
       distinct ordinals, so we get an `f`-`α`-homogeneous `n`-set. Contradiction. ∎

**Lemma 8 (ramification, exponent 3).** Let `κ ≥ ℵ_0`, `1 ≤ k < ω`, `n_1,…,n_k < ω`. If
`λ ↛ (κ, n_1, …, n_k)^3`, then `λ ≤ 2^{<κ}`.

*Proof* [demostrado from C2, C3; standard Erdős–Rado tree].
1. Let `f : [λ]^3 → {0,…,k}` be a witness. For `y < λ` define `P(y) ⊆ y` by recursion on
   `x < y`: `x ∈ P(y)` iff `f(a,b,x) = f(a,b,y)` for all `a<b` in `P(y) ∩ x`.
2. **(T1)** If `x ∈ P(y)` then `P(x) = P(y) ∩ x`.
   - Induct on `x' < x`. Assume `P(x) ∩ x' = P(y) ∩ x'`.
   - For `a<b` in this set, `f(a,b,x) = f(a,b,y)`, because `x ∈ P(y)` and `a,b < x`.
   - So the conditions for `x' ∈ P(x)` and `x' ∈ P(y)` coincide.
   - Hence `x ◁ y :⟺ x ∈ P(y)` is a tree order whose predecessor sets are the `P(y)`.
3. **(T2)** For `a<b<x` in `B = P(y)∪{y}`: `f(a,b,x) = f(a,b,y) =: g(a,b)`. This is the
   definition, since `x ∈ P(y)` and `a,b ∈ P(y) ∩ x`.
4. **(T3)** `|P(y)| < κ`.
   - Otherwise take `B' ⊆ P(y)` with `|B'| = κ` and apply (C2) to `g` on `[B']^2`, split
     into "0" versus "non-0".
   - A `g`-0-homogeneous set of size `κ` is `f`-0-homogeneous by (T2).
   - An infinite set where `g ≠ 0` contains, by (C3), an infinite `g`-`i`-homogeneous set.
     That set is `f`-`i`-homogeneous by (T2) and has more than `n_i` elements.
   - So the height `ht(y)`, the order type of `P(y)`, is an ordinal `< κ`.
5. **(T4)** Let `L_ξ = {y : ht(y) = ξ}`.
   - For `y ∈ L_ξ`, let `(p_η)_{η<ξ}` enumerate `P(y)` increasingly and put
     `Φ_y(η,η') = f(p_η,p_{η'},y)`.
   - Uniqueness: if `y < y'`, `P(y) = P(y')` and `f(a,b,y) = f(a,b,y')` for all
     `a<b ∈ P(y)`, then `y ∈ P(y')` by the recursion. This is false. So a node is determined
     by its predecessor set and its "type".
   - From this, by induction on `η` (using (T1), (T2)): if `Φ_y = Φ_{y'}`, the
     enumerations of `P(y)` and `P(y')` coincide, and then `y = y'`.
   - Hence `|L_ξ| ≤ (k+1)^{|ξ|·|ξ|}`. This is finite for finite `ξ` and `≤ 2^{|ξ|}`
     otherwise.
6. **(T5)** `λ = ⋃_{ξ<κ} L_ξ`, so `λ ≤ κ·sup_{ν<κ} 2^ν = 2^{<κ}`. Here `κ ≤ 2^{<κ}` for
   every infinite `κ`. ∎

**Theorem 9 (`r = 3`).** Let `λ ≥ ℵ_0`, `γ ≥ 2`, and `κ_α > 3` for all `α`. Then
NSU(λ, 3, κ̄) holds, except possibly when all of the following hold:

> (★★) exactly one target `κ := κ_{α_0}` is infinite; `κ` is singular and
> `cf κ → (cf κ)^2_2`, i.e. `cf κ` is `ω` or weakly compact; `γ = 2` and the other target
> is `4`; `λ = 2^{<κ} > κ`; and `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ`.

In (★★), NSU says: `2^{<κ} ↛ (κ,4)^3` implies `2^{2^{<κ}} ↛ (κ,5)^4`.

*Proof* [demostrado from C1, C3, C6, C7, C14, Prop. 1, Lemma 2, Theorem C, Theorem 6,
Prop. 7, Lemma 8].
1. By Prop. 1 assume all `κ_α ≤ λ`.
2. *Two or more infinite targets:* Prop. 7.
3. *Exactly one infinite target, and it is regular:* (C6) with `s = 4`.
4. *No infinite target:* if `γ` is finite, (C3) gives `λ → (κ_α)^3`, so the hypothesis
   fails; if `γ` is infinite, argue as in step 6.
5. From now on exactly one `κ_{α_0} = κ` is infinite and it is singular;
   `F = γ∖{α_0}`, and all `n_β ≥ 4`.
6. *`F` infinite.*
   - Lemma 2 with `c = 8` frees `β_0,…,β_7 ∈ F`.
   - (C7) with `s = 4` gives a colouring of `[2^λ]^4` with 8 extra colours of target 5 and
     the colours `α ∉ {β_i}` with targets `κ_α+1`.
   - Send the 8 extra colours to `β_0,…,β_7`, whose targets are `n_{β_i}+1 ≥ 5`.
7. *`F` finite.* Lemma 8 (with `k = |F| ≥ 1`) gives `λ ≤ 2^{<κ}`. Fix `β ∈ F`.
8. *`cf κ ↛ (cf κ)^2_2`.* Theorem C(ii) gives `2^λ ↛ (κ, 5)^4`. Use its two colours as
   `α_0` and `β`; the target of `β` is `n_β+1 ≥ 5`, and the other colours are unused.
9. *`2^λ ≤ 2^{2^ν}` for some infinite `ν < κ`.*
   - (C1) with `s = 3` gives `2^ν ↛ (ν^+, 4)^3`.
   - (C6) with `s = 4` and the regular target `ν^+` gives `2^{2^ν} ↛ (ν^+, 5)^4`, hence
     `2^λ ↛ (ν^+, 5)^4`.
   - `ν^+ < κ`, because a singular cardinal is a limit. Recolour as in step 8.
10. *`λ = κ`.* Theorem 6 and the same recolouring.
11. *What is left.* Now `cf κ → (cf κ)^2_2`, `λ ≠ κ`, and `2^λ > 2^{2^ν}` for every
    `ν < κ`.
    - If `λ < 2^{<κ}`, then `λ < 2^ν` for some `ν < κ`, and `2^λ ≤ 2^{2^ν}`. So
      `λ = 2^{<κ} > κ` and `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ`.
    - Put `K = 2^{2^{<κ}}` and use the notation of (C14), with the book's base `κ`
      replaced by our `K`.
      - `L^1 = L_3(K) = 2^{<κ}`. Every `ρ < 2^{<κ}` is `< 2^ν` for some `ν < κ`, so
        `2^ρ ≤ 2^{2^ν} < K`.
      - `L^2 = L_3(2^{<κ}) = κ`. If `2^ρ ≥ 2^{<κ}` for some `ρ < κ`, then
        `2^{<κ} = 2^ρ` and `K = 2^{2^ρ}`, which is excluded.
    - Condition (12) of (C14) holds with exponent `4`: `2^{<L^2} = 2^{<κ} = L^1`, and
      `κ ↛ (κ)^2_2` for singular `κ` (colour pairs inside the blocks of a cofinal
      partition `0` and pairs across blocks `1`).
    - Take `λ_0 = κ = L^2`.
      - If `γ ≥ 3`, (C14)(v) gives `K ↛ (κ_α+1)^4_{α<γ}`.
      - If `γ = 2` and the finite target `n` satisfies `n+1 ≥ 6`, (C14)(i) gives the same.
    - The remaining case, `γ = 2` and `n = 4`, is (★★). ∎

*Status.*
* Steps 2–4 are known (EHMR84 Lemma 24.1 c), b), e)).
* Step 6 is known: Case 1 of the proof of EHMR84 Lemma 39.3 (p. 243) uses (24.3) (= C7) plus
  absorption.
* Steps 7 and 9–11 are an easy combination of known results:
  - Lemma 8 is the Erdős–Rado ramification;
  - step 9 is EHMR84 Lemma 40.2 (p. 244);
  - step 10 is Theorem 6;
  - step 11 is EHMR84 Lemma 40.5.
* EHMR84 Theorem 41.1 records what these steps leave open as its "(Exception 2)", which
  *"leads to Problem 40.6"* (pp. 255–256).
* **Step 8 is new: it uses Theorem C.** It removes from the open configuration every singular
  `κ` with `cf κ ↛ (cf κ)^2_2`. Before Theorem C, the open configuration was (★★) without
  the condition on `cf κ`. It included `κ = ℵ_{ω_1}`, which is EHMR84 Problem 40.6(ii).
* Steps 9–11 do not look at `cf κ`. So what step 8 adds to the known results is exactly
  that configuration: `γ = 2`, other target `4`, `λ = 2^{<κ} > κ` and
  `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ`, now with `cf κ ↛ (cf κ)^2_2`. Every other case
  that step 8 covers is also covered by steps 9–11.

**Proposition 10 (the new instances are not vacuous).** Let `κ` be singular with
`θ = cf κ`, and assume `θ ↛ (θ, 4)^3`. This holds, for instance, whenever `θ` is a successor
cardinal: then `θ ≤ 2^ρ` with `θ = ρ^+`, and (C1) applies. Then `2^{<κ} ↛ (κ, 4)^3`.

So the instances of (★★) without the condition on `cf κ` really occur. If moreover
`2^{<κ} > κ` and `2^{2^ν} < 2^{2^{<κ}}` for all `ν < κ`, the hypothesis of NSU holds with
`λ = 2^{<κ}`, `γ = 2` and targets `(κ, 4)`, and Theorem 9 step 8 settles it non-vacuously.

*Status.* **Known**: EHMR84 Corollary 25.4 (iii), p. 141 (quoted in §0), under the
equivalent hypothesis `cf κ ↛ (cf κ)^2_2`. The short proof below is kept as an illustration.

*Proof* [demostrado from C1].
1. Fix strictly increasing infinite cardinals `(τ_i)_{i<θ}` cofinal in `κ`. Then
   `2^{<κ} = sup_i 2^{τ_i}`.
2. Cut the ordinal `2^{<κ}` into the intervals
   `B_i = [sup_{j<i} 2^{τ_j}, 2^{τ_i})`. They partition `2^{<κ}` and `|B_i| ≤ 2^{τ_i}`.
3. By (C1), each `B_i` carries `G_i : [B_i]^3 → 2` with no 0-homogeneous set of size
   `τ_i^+` and no 1-homogeneous 4-set. Let `g : [θ]^3 → 2` witness `θ ↛ (θ,4)^3`.
4. Colour a triple `T`:
   - with `G_i(T)` if `T ⊆ B_i`;
   - with `g({i,j,k})` if `T` meets three blocks `i<j<k`;
   - with `0` if `T` meets exactly two blocks.
5. Let `H` be 0-homogeneous and `I_H = {i : H ∩ B_i ≠ ∅}`.
   - Each `|H ∩ B_i| ≤ τ_i`.
   - If `|I_H| ≥ 3`, triples taken from three blocks show that `I_H` is
     `g`-0-homogeneous, so `|I_H| < θ`.
   - In all cases `I_H ⊆ i_0` for some `i_0 < θ`, as `θ` is regular. Then
     `|H| ≤ Σ_{i<i_0} τ_i < κ`, since `i_0 < cf κ`.
6. Let `Q` be a 1-homogeneous 4-set.
   - If `Q` meets some block in two or three points and another block in at least one,
     it contains a triple meeting exactly two blocks. That triple has colour 0.
   - Otherwise `Q` lies in one block, giving a `G_i`-1-homogeneous 4-set, or meets four
     blocks, giving a `g`-1-homogeneous 4-set. Both are impossible. ∎

*Remarks on (★★)* [heurístico, with citations].
* For `cf κ = ω`, (★★) is the setting of EHMR84 Problem 40.6(i) (p. 251): *"Assume that
  2^{<ℵ_ω}>ℵ_ω and 2^{2^{<ℵ_ω}}>2^{2^{ℵ_n}} for all n<ω. Is it true that (a)
  2^{<ℵ_ω}→(ℵ_ω,4)^3 or (b) 2^{2^{<ℵ_ω}}→(ℵ_ω,5)^4?"*
  - If (a) holds, NSU is vacuous there.
  - If (a) fails and (b) holds, #1167 has a negative answer.
  - (16)(a) was already EHMR84 Problem 22.2. It is Hajnal's conjecture. A remark on
    erdosproblems.com/1219 records it as open, citing Komjáth 2025. Problem #1219 itself
    is the pair relation `2^{<ℵ_ω} → (ℵ_ω)^2`, which Shelah proved (C17); the community
    database lists it as proved, with a Lean proof.
* In (★★), EHMR84 Lemma 40.5 gives `2^{2^{<κ}} ↛ (κ,6)^4` and `2^{2^{<κ}} ↛ (κ,5,5)^4`
  (listed for `ℵ_ω` on p. 251). So only the target pair `(κ, 5)` is missing.
* Theorem C cannot simply be extended to `cf κ = ω` with `λ = 2^{<κ}`. Under the cardinal
  arithmetic of (★★), Shelah's (C17) gives `2^{<κ} → (κ)^2_2`. So there is no linear order
  for Theorem A to use, and for `ℵ_ω` the relation of Theorem C(i) is even false (relation
  (8) on p. 246).

## 5. `r = 2` with singular targets

**Lemma 11 (ramification, exponent 2).** Let `μ ≥ ℵ_0`, let `κ > μ` be a limit cardinal,
and let `(n_α)_{α∈F'}` be finite with `|F'| ≤ μ`. If `λ ↛ (κ, (n_α)_{α∈F'})^2`, then
`λ ≤ σ(κ,μ) := sup{ν^μ : μ ≤ ν < κ}`.

*Proof* [demostrado from the same tree as Lemma 8].
1. Let `f : [λ]^2 → {0} ∪ F'` witness the relation. Define `P(y)`: `x ∈ P(y)` iff
   `f(a,x) = f(a,y)` for all `a ∈ P(y) ∩ x`.
2. As in (T1)–(T2) this is a tree, and along `B = P(y)∪{y}` we have
   `f(a,x) = f(a,y) =: c(a)` for `a < x` in `B`.
3. For each `α ∈ F'`, `{a ∈ P(y) : c(a) = α}` is `α`-homogeneous, so it has fewer than
   `n_α` elements. So at most `μ` elements of `P(y)` have non-zero `c`.
4. `{a ∈ P(y) : c(a) = 0}` is 0-homogeneous, so it has size `< κ`. Hence `|P(y)| < κ`.
5. As in (T4), `y ↦ Φ_y` (with `Φ_y(η) = c(p_η) = f(p_η, y)`) is injective on `L_ξ`, and
   `|supp Φ_y| ≤ μ`. So `|L_ξ| ≤ |[ξ]^{≤μ}|·(1+μ)^μ ≤ max(|ξ|,μ)^μ`.
6. Hence `λ ≤ κ·sup_{ξ<κ} max(|ξ|,μ)^μ = σ(κ,μ)`, using `κ ≤ σ(κ,μ)` since `κ` is a limit
   cardinal `> μ`. ∎

*Status.* **Known.** It is a special case of EHMR84 Theorem 35.4 b)(ii), p. 222.
* The book's logarithm is `L_κ(λ) = min{ρ : ν^ρ ≥ λ for some ν < κ}` (Section 7, p. 45).
* If `λ > σ(κ,μ)`, then `κ < λ` and `L_κ(λ) > μ`. So the sequence `⟨κ, (ω)_μ⟩`, which
  dominates `⟨κ, (n_α)_{α∈F'}⟩`, satisfies the book's conditions (3)–(8) of Lemma 35.3 with
  the book's `ρ = L_κ(λ)`, `α = 0`, `σ = ω`, `β = μ` and `τ = 0`.
* Case (ii) of Theorem 35.4 b) (target below the base) then gives `λ → (κ, (ω)_μ)^2`.

The proof above is the standard Erdős–Rado tree. It is kept because Lemma 11A uses it.

**Lemma 11A (Erdős–Rado for pairs)** [demostrado from the tree of Lemma 11]. For every
infinite cardinal `κ` and every cardinal `γ < cf κ`: `(2^{<κ})^+ → (κ)^2_γ`.

*Status.* **Known.** EHMR84 Corollary 17.6, relation (24), p. 98, with `λ = 3`, `ρ = κ`,
`τ_1 = γ` and `τ_2 = 0`, gives `(2^{<κ})^+ → (2^{<κ}, (κ)_γ)^2`. (The book's under-tilde
denotes the weak power, and `3^{<κ} = 2^{<κ}`.) Hajnal–Larson [HL10], Theorem 2.9 with
`r = 2`, gives even `(2^{<κ})^+ → (κ+1)^2_γ`. The short proof is kept for completeness.

*Proof.*
1. Let `f : [(2^{<κ})^+]^2 → γ`. Build the tree of Lemma 11, steps 1–2, with colour set
   `γ`. Along `P(y) ∪ {y}`, `f(a,x) = c(a)` for `a < x`.
2. As in (T4), a node of height `ξ` is determined by `(c(p_η))_{η<ξ} ∈ γ^ξ`. So for
   `ξ < κ` the level `L_ξ` has at most `γ^{|ξ|} ≤ 2^{max(γ,|ξ|)} ≤ 2^{<κ}` elements.
3. If every `|P(y)| < κ`, all heights are `< κ`. Then `(2^{<κ})^+ = ⋃_{ξ<κ} L_ξ` has size
   `≤ κ · 2^{<κ} = 2^{<κ}`, which is false.
4. So some `|P(y)| ≥ κ`. The map `c` splits `P(y)` into `γ < cf κ` classes, and one class
   has size `≥ κ`. That class is `f`-homogeneous. ∎

**Theorem 12 (block product).** Let `κ` be singular and `μ ≥ ℵ_0` with `cf κ ≤ 2^μ`. Then
`2^κ ↛ (κ, (4)_μ)^3`.

*Status.* **Known**: this is (C10), EHMR84 Corollary 25.7, proved there by "pseudo
stepping-up" (Theorem 25.6). The proof below was found independently and is included for
completeness; it uses the same idea of blocks.

*Proof* [demostrado from C1, Fact L and Fact M].
1. **Setup.**
   - Let `θ = cf κ`, and let `(τ_i)_{i<θ}` be strictly increasing infinite cardinals
     cofinal in `κ`, with `τ_i > sup_{j<i} τ_j`.
   - Let `C_i = {ν : sup_{j<i}τ_j ≤ ν < τ_i}` (ordinal intervals). They partition `κ` and
     `|C_i| = τ_i`. Write `ℓ(ν) = i` for `ν ∈ C_i`.
   - For `x ∈ V = 2^κ`, let `x_i = x↾C_i`.
2. **Ingredients.**
   - (C1) with `s = 3` gives `G_i : [2^{C_i}]^3 → 2` with no 0-homogeneous set of size
     `τ_i^+` and no 1-homogeneous 4-set. Transfer it through any bijection
     `2^{C_i} ≅ 2^{τ_i}`; `G_i` need not respect `<_lex`.
   - Since `θ ≤ 2^μ`, fix an injection `ι : θ → 2^μ` and put
     `h({i,j}) = δ(ι(i), ι(j)) ∈ μ`. The colouring `h` has no monochromatic triangle: three
     distinct 0-1 sequences cannot pairwise first differ at the same place.
   - Colours: `0` (target `κ`), `a`, and `(t,ν)` for `t < 2`, `ν < μ`. That is `1+2μ = μ`
     colours of target 4.
3. **Definition of `χ`.** For `x <_lex y <_lex z` let `d_1 = δ(x,y)`, `d_2 = δ(y,z)`
   (distinct by Fact L) and `b_j = ℓ(d_j)`.
   - *Same block* (`b_1 = b_2 = i`): `x,y,z` agree below `C_i`. Their restrictions
     `x_i, y_i, z_i` are pairwise distinct, since `δ(x,z) = min(d_1,d_2) ∈ C_i`. Put
     `χ = 0` if `G_i({x_i,y_i,z_i}) = 0`, and `χ = a` otherwise.
   - *Different blocks:* `χ = (t, h({b_1,b_2}))`, where `t = 0` if `d_1 < d_2` and `t = 1`
     otherwise.
4. **No 0-homogeneous `Y` of size `κ`.** Let `|Y| ≥ 3` with `χ ≡ 0`. Then every triple of
   `Y` is "same block".
   - In a same-block triple all three `δ`'s lie in one block: the two consecutive ones by
     definition, and the third is their minimum (Fact L).
   - Fix `x_0 ≠ x_1` in `Y` and let `i = ℓ(δ(x_0,x_1))`. For `u ∉ {x_0,x_1}`, the triple
     `{x_0,x_1,u}` gives `δ(x_0,u) ∈ C_i`. For `u,v ∉ {x_0}`, the triple `{x_0,u,v}`
     contains the pair `{x_0,u}`, so `δ(u,v) ∈ C_i`. So all `δ`'s of pairs of `Y` lie in
     `C_i`.
   - Hence `y ↦ y_i` is injective on `Y`, and its image is `G_i`-0-homogeneous. So
     `|Y| ≤ τ_i < κ`.
5. **No `a`-homogeneous 4-set.** The same argument gives a `G_i`-1-homogeneous 4-set,
   which does not exist.
6. **No `(t,ν)`-homogeneous 4-set.** Let `x_1 <_lex x_2 <_lex x_3 <_lex x_4` with
   `e_j = δ(x_j,x_{j+1})`.
   - The triples `{x_1,x_2,x_3}` and `{x_2,x_3,x_4}` have orientation `t`. So
     `e_1 < e_2 < e_3` (`t = 0`) or `e_1 > e_2 > e_3` (`t = 1`).
   - By Fact M all three pairs from `{e_1,e_2,e_3}` occur as δ-pairs. Every triple is
     "different blocks", so `ℓ(e_1), ℓ(e_2), ℓ(e_3)` are pairwise distinct. They form an
     `h`-monochromatic triangle of colour `ν`, which is impossible. ∎

**Theorem 13 (`r = 2`, one singular infinite target).** Let `r = 2`, `γ ≥ 2`, `κ_α > 2`,
and suppose exactly one target `κ := κ_{α_0}` is infinite and it is singular. Let
`F = γ∖{α_0}` and `μ = |F|`. Then NSU(λ, 2, κ̄) holds in each of the following cases:

1. `μ` is finite;
2. `κ > λ`;
3. `μ` is infinite and `λ ≤ 2^μ`;
4. `μ` is infinite and `κ ≤ μ^+` (equivalently `κ ≤ μ`, since `κ` is singular);
5. `μ` is infinite, `cf κ ≤ 2^μ`, and `λ = κ`;
6. `μ` is infinite, `cf κ ≤ 2^μ`, and `ν^μ < κ` for every `ν < κ`.

In particular, NSU(λ, 2, κ̄) holds for every `λ`:
* (a) if `κ` is a strong limit with `cf κ ≤ 2^μ`, e.g. any strong limit of countable
  cofinality;
* (b) in ZFC, if `κ = ℵ_ω` and `μ ≤ ℵ_0`;
* (c) under GCH, if `cf κ ≤ μ^+`.

*Proof* [demostrado from Prop. 1, Lemmas 4 and 11, Theorem 12, Fact M, C9, C12].
1. *Case 2* is Prop. 1. *Case 1:* if `κ ≤ λ`, Lemma 4(b) shows that the hypothesis of NSU
   fails.
2. *Case 3.* Fix an injection `c : λ → 2^μ`. For `x <_lex y <_lex z` in `2^λ` let
   `d_1 = δ(x,y)`, `d_2 = δ(y,z)`, and colour the triple by `(t, δ(c(d_1), c(d_2)))`, with
   `t = 0` iff `d_1 < d_2`.
   - In a homogeneous 4-set, as in Theorem 12 step 6, `e_1<e_2<e_3` or `e_1>e_2>e_3`. By
     Fact M, `c(e_1), c(e_2), c(e_3)` are three distinct elements of `2^μ` that pairwise
     first differ at the same place. This is impossible.
   - So `2^λ ↛ (4)^3_{2×μ}`. Recolour the `2×μ ≅ μ` colours bijectively onto `F`; the
     targets satisfy `n_β+1 ≥ 4`. (This is relation (11) on p. 142 of EHMR84,
     `2^{2^ρ} ↛ (4)^3_ρ`.)
3. *Case 4.* If `λ ≤ 2^μ`, use case 3. If `λ > 2^μ`, (C9) applied to the `1+μ = μ` colours
   gives a homogeneous set of size `μ^+` for some colour. It cannot be a finite colour, so
   it is an `α_0`-homogeneous set of size `μ^+ ≥ κ`, and the hypothesis of NSU fails.
4. *Case 5.* Theorem 12 (= C10) gives `2^κ ↛ (κ,(4)_μ)^3`. Recolour the `μ` colours of
   target 4 onto `F`.
5. *Case 6.* Taking `ν = 2` gives `2^μ < κ`, so `κ > μ`. By cases 2 and 3 we may assume
   `κ ≤ λ` and `λ > 2^μ`. Since `κ` is a limit cardinal `> μ`, Lemma 11 gives
   `λ ≤ σ(κ,μ) ≤ κ`. Hence `λ = κ`, which is case 5.
6. *(a).* If `μ` is finite, case 1. If `μ ≥ κ`, case 4. If `ℵ_0 ≤ μ < κ`, then
   `ν^μ ≤ 2^{max(ν,μ)} < κ` for `ν < κ`, which is case 6.
7. *(b).* If `μ` is finite, case 1. Let `μ = ℵ_0`.
   - If `2^{ℵ_0} < ℵ_ω`, then by (C12) `ℵ_n^{ℵ_0} = ℵ_n·2^{ℵ_0} < ℵ_ω`. Also
     `cf ℵ_ω = ℵ_0 ≤ 2^{ℵ_0}`. This is case 6.
   - If `2^{ℵ_0} ≥ ℵ_ω`, then `σ(ℵ_ω,ℵ_0) = sup_n ℵ_n^{ℵ_0} = 2^{ℵ_0}`. If the hypothesis
     of NSU holds, Lemma 11 gives `λ ≤ 2^{ℵ_0}`, which is case 3.
8. *(c).* If `μ` is finite, case 1. If `μ ≥ κ`, case 4. If `ℵ_0 ≤ μ < κ`, then under GCH
   `ν^μ ≤ max(ν,μ)^+ < κ` for `ν < κ`, and `cf κ ≤ μ^+ = 2^μ`. This is case 6. ∎

*Status.*
* Known: cases 2, 3 and 5 (Prop. 1; relation (11) on p. 142 of EHMR84; EHMR84 Cor. 25.7).
* Easy: case 1 (Lemma 4(b)) and case 4 (Erdős–Rado).
* Case 6 and (a), (b) are an easy combination of known results: Lemma 11 is a special case
  of EHMR84 Theorem 35.4 b)(ii) (p. 222; see the status of Lemma 11), and the rest is
  Prop. 1 and Cor. 25.7. So Theorem 13 is not new. It is included because it locates the
  open part.
* (c) can also be obtained from EHR65 Theorem 14 (p. 129, the GCH version of Theorem 12)
  together with Lemma 11.
* ErHa71 (p. 20) call this configuration (`r = 2`, one singular target, all others finite)
  *"the most difficult case"*, adding *"we cannot prove the statement even assuming
  G.C.H."*. Under GCH, (a)–(c) together cover exactly `cf κ ≤ μ^+`. The part that stays open
  even under GCH is `cf κ > μ^+`. It contains their Problem 1 (= #1218, Prop. 16), and
  Theorem 13 does not touch it.

**Corollary F (`r = 2`, singular targets via Theorem C).** Let `r = 2` and `κ_α > 2`.
* (a) Suppose two targets `κ_{α_0}, κ_{α_1}` (`α_0 ≠ α_1`) are `≥ κ`, where `κ` is
  singular with `cf κ ↛ (cf κ)^2_2`. Then NSU(λ, 2, κ̄) holds for every `λ ≤ 2^{<κ}`. If
  moreover every target is `≤ κ` and `γ < cf κ`, it holds for every `λ`.
* (b) If `γ = 2` and both targets equal the same singular cardinal `κ`, then
  NSU(λ, 2, (κ,κ)) holds for every `λ`, with no condition on `cf κ`.

*Proof* [demostrado from Theorem C, Lemma 11A, Cor. 3A, C4 a), C16, C17].
1. **(a).** Theorem C(i) gives `2^λ ↛ (κ, κ)^3`. Use its two colours as `α_0` and `α_1`;
   their targets `κ_{α_i}+1` are `≥ κ`, and the other colours are unused.
   - Now suppose every target is `≤ κ` and `γ < cf κ`. If `λ > 2^{<κ}`, Lemma 11A gives
     `λ → (κ)^2_γ`. Every colouring of `[λ]^2` then has a homogeneous set of size
     `κ ≥ κ_α` in some colour `α`, so the hypothesis of NSU fails.
2. **(b).** Assume `λ ↛ (κ,κ)^2`. Lemma 11A with `γ = 2` gives `λ ≤ 2^{<κ}`.
   - If `cf κ ↛ (cf κ)^2_2`: part (a).
   - If `λ ≤ 2^ν` for some infinite `ν < κ`:
     - Cor. 3A gives `λ ↛ (ν^+, ν^+)^2`;
     - (C4) a), with the regular target `ν^+`, gives `2^λ ↛ (ν^+, ν^+)^3`;
     - `ν^+ < κ`, so `2^λ ↛ (κ, κ)^3`.
   - Otherwise `λ = 2^{<κ}` and `2^ν < 2^{<κ}` for every `ν < κ`, and
     `cf κ → (cf κ)^2_2`.
     - If `2^{<κ} > κ`, (C17) gives `2^{<κ} → (κ)^2_2`, so the hypothesis fails.
     - If `2^{<κ} = κ`, then `λ = κ`. (C16) gives `κ ↛ (κ, (cf κ)^+)^2`. (C4) a), with the
       regular target `(cf κ)^+`, gives `2^κ ↛ (κ, (cf κ)^+)^3`, hence
       `2^κ ↛ (κ,κ)^3`. ∎

*Status.*
* (a) is **new** only where Theorem C is: `λ = 2^{<κ} > κ` with `2^{2^ν} < 2^{2^{<κ}}` for
  every `ν < κ`. For the other `λ ≤ 2^{<κ}` it follows from known results, as in the status
  of Theorem C. Its last sentence adds only Lemma 11A, which is known.
* In (b), only the first case can be new, and only in the same region. It contains the
  `r = 2` instance behind EHMR84
  Problem 40.4: `λ = 2^{<ℵ_{ω_1}}`, targets `(ℵ_{ω_1}, ℵ_{ω_1})`, with
  `2^{<ℵ_{ω_1}} ↛ (ℵ_{ω_1}, ℵ_{ω_1})^2` by EHMR84 Corollary 21.5 (iii).
* The other cases of (b) are known results. Together they settle the two-colour case
  `(κ, κ)` completely.

**Proposition 14 (`r = 2`, several singular targets).** Let `r = 2`, `κ_α > 2`,
`κ_α ≤ λ`, and suppose at least two targets are infinite and all infinite targets are
singular. Let `κ*` be the least infinite target. NSU(λ, 2, κ̄) holds if:
* (i) `λ ≤ 2^ν` for some infinite `ν < κ*`; or
* (ii) `F` is infinite and `λ ≤ 2^{|F|}`; or
* (iii) `λ = κ_{α_1}` for some `α_1`, and `(cf λ)^+ ≤ κ_{α_0}` for some infinite target
  `α_0 ≠ α_1`.

*Status.* **Easy.** (i) and (iii) are short consequences of (C4) a); (ii) is Theorem 13,
case 3.

*Proof* [demostrado from Cor. 3A, Theorem 13 case 3, (C4) a)]. In (i) and (iii) we show
`λ ↛ (κ'_α)^2` for targets `κ'_α ≤ κ_α` with two infinite ones, one of them regular. Then
(C4) a) gives `2^λ ↛ (κ'_α+1)^3`, hence `2^λ ↛ (κ_α+1)^3`. Unused colours keep
`κ'_α = κ_α`.
* (i) Corollary 3A gives `λ ≤ 2^ν ↛ (ν^+)^2_2`. Use this colouring with two infinite
  targets `α_0, α_1` and put `κ'_{α_0} = κ'_{α_1} = ν^+`. This is regular and
  `ν^+ < κ* ≤ κ_{α_i}`, since `κ*` is a limit.
* (ii) Use the colouring of Theorem 13, case 3, with values in `F`.
* (iii) Write `λ = ⊔_{i<θ} B_i` with `θ = cf λ` and `|B_i| < λ`. Colour pairs inside one
  block with `α_1`, and pairs across blocks with `α_0`.
  - An `α_1`-homogeneous set lies in one block, so it has size `< λ = κ_{α_1}`.
  - An `α_0`-homogeneous set meets each block at most once, so it has size `≤ θ`.
  - Put `κ'_{α_0} = θ^+ ≤ κ_{α_0}` and `κ'_{α_1} = λ`. ∎

**Proposition 15 (why stepping up an arbitrary `f` fails for singular targets).** Let `κ` be
singular, `θ = cf κ`, and `κ = ⊔_{i<θ} B_i` a partition into consecutive infinite intervals
with `|B_i| < κ`. Let `c_i = min B_i`. For `x < y` define:
* `f({x,y}) = 0` if `x, y` lie in the same block, or if `x = c_i` where `x ∈ B_i`,
  `y ∈ B_j`, `i < j`;
* `f({x,y}) = 1+i` otherwise, where `x ∈ B_i`.

Then:
1. `f` witnesses `κ ↛ (κ, (3)_θ)^2`;
2. the stepped-up colouring `F_f(x<_lex y<_lex z) = 0` if `f({d_1,d_2}) = 0`, and
   `(t, f({d_1,d_2}))` otherwise, has a 0-homogeneous set of size `κ`.

*Status.* **Easy** (an example).

*Proof* [demostrado].
1. **Part 1.**
   - A 0-homogeneous set contains at most one point (a spine point `c_i`) from every block
     except the last block it meets, if there is one.
   - So its size is at most `θ + |B_j| < κ`, where `B_j` is that last block, or at most
     `θ` if there is no last block.
   - A triangle of colour `1+i` would need all three pairs to have smaller element in
     `B_i` and in different blocks. Impossible.
2. **Part 2.**
   - Let `y_{j,ν}` be the indicator function of `{c_j, ν}`, for `ν ∈ B_j∖{c_j}`, and
     `Y = {y_{j,ν}}`. Then `|Y| = Σ_j |B_j∖{c_j}| = κ`.
   - For `j < j'`: `δ(y_{j,ν}, y_{j',ν'}) = c_j`. Within `Y_j`, `δ ∈ B_j`.
   - A triple meeting `Y_j` twice and `Y_{j'}` once has `δ`-pair `{d, c_{min(j,j')}}` with
     `d ∈ B_j`. This pair is in one block or has smaller element a spine point `c_{j'}`.
   - A triple meeting three `Y_j`'s has pair `{c_{j_1}, c_{j_2}}`. A triple inside one
     `Y_j` stays in `B_j`.
   - All these pairs have `f = 0`. ∎

So the naive transfer of `f` fails. Theorem 12 avoids it by not using `f` at all, which
only works when `cf κ ≤ 2^μ`. Theorem A avoids it when `f` comes from a linear order: then a
comb such as `Y` is not homogeneous, because the colour of a triple records the in-order of
its two splitting nodes, and the in-order is transitive.

**Proposition 16 (#1167 contains EHMR84 Problem 25.8 = #1218).** If NSU holds in every
instance (a positive answer to #1167), then under GCH
`ℵ_{β+1} ↛ (ℵ_β, (4)_{ℵ_0})^3` for `β = ω_{ω+1}`. This is EHMR84 Problem 25.8 (p. 144) and
erdosproblems #1218.

*Status.* **Known**: EHMR84 p. 144 notes that Lemma 24.1 *"is not applicable here to deduce
(14)"*. ErHa71 (p. 20) state the same question as Problem 1 and point to it as the obstacle
in *"the most difficult case"*. So it was already known to be an instance of #1167.

*Proof* [demostrado from C11].
1. Under GCH, (C11) gives `ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_{ℵ_0})^2`; call the witness `g`.
2. Let `κ = ℵ_β`, so `cf κ = ℵ_{ω+1}`. Write `κ = ⊔_{i<ω_{ω+1}} B_i` with `|B_i| < κ`.
3. Colour pairs inside a block `0`, and a pair in blocks `i ≠ j` by `g({i,j})`.
4. A 0-homogeneous set meets a `g`-0-homogeneous, hence bounded, set of blocks. So it has
   size `< κ`. A triangle of a non-zero colour lies in three distinct blocks, where `g` has
   none.
5. So `κ ↛ (κ,(3)_{ℵ_0})^2`. This is relation (16) on p. 144 of EHMR84, which the book
   derives from (15) via its Corollary 21.2. NSU with `λ = κ` and `r = 2`, together with
   `2^κ = κ^+`, gives the claim. ∎

The previous version of this file also listed EHMR84 Problems 40.4 and 40.6(ii) here, as
instances of #1167 that a positive answer would settle. Corollary D now proves both.

[remark] So a complete positive solution of #1167 would settle Problem 25.8 (= #1218; already
EHR65 Problem 2 and ErHa71 Problem 1). `counterexample.md` shows that there can be no such
solution in ZFC: in a model without GCH the implication fails for `r = 2`, with a singular
target `κ = λ` and `ω` further targets 3. #1218 itself is a question under GCH, and that model
says nothing about it.

## 6. Summary of what is settled in ZFC

By [`positive.md`](positive.md) every row holds if `V = L`. So "open in ZFC" means: not refutable
in ZFC, and not known to be provable. In the last row the implication is independent.

| Case (all `κ_α ≤ λ`; otherwise Prop. 1) | Status |
|---|---|
| `r ≥ 4` | known: EHMR84 Lemma 24.1 d), e) |
| `r = 3`, ≥ 2 infinite targets | known: Lemma 24.1 c); reproved in Prop. 7 |
| `r = 3`, one infinite target, regular | known: Lemma 24.1 b) (= EHR65 5B) |
| `r = 3`, no infinite target | known: Lemma 24.1 e); `γ` infinite as in Theorem 9 step 6 |
| `r = 3`, one singular target, infinitely many finite colours | known: EHMR84 Lemma 39.3, Case 1 (Theorem 9, step 6) |
| `r = 3`, one singular target `κ`, finitely many finite colours, `cf κ ↛ (cf κ)^2_2` | settled: Theorem 9, step 8 (Theorem C). **New** only for `γ = 2`, other target 4, `λ = 2^{<κ} > κ`, `2^{2^ν} < 2^{2^{<κ}}` for all `ν < κ`; the rest also follows from steps 9–11 |
| `r = 3`, one singular target `κ`, finitely many finite colours, `cf κ → (cf κ)^2_2`, not (★★) | easy from known results: Theorem 9, steps 9–11 (EHMR84 Lemmas 40.2, 40.5; Cor. 19.8 + Thm. 25.1) |
| `r = 3`, configuration (★★) (`cf κ` is `ω` or weakly compact) | open in ZFC: EHMR84 Thm 41.1 (Exception 2); for `ℵ_ω` the setting of Problem 40.6(i) |
| `r = 2`, no infinite target | known: Lemma 24.1 e) |
| `r = 2`, ≥ 2 infinite targets, one regular | known: Lemma 24.1 a) |
| `r = 2`, exactly one infinite target, regular | known: EHMR84 Lemma 39.3, Case 2 (Theorem 5) |
| `r = 2`, two targets `≥ κ`, `κ` singular, `cf κ ↛ (cf κ)^2_2`, `λ ≤ 2^{<κ}` | settled: Corollary F(a). **New** only for `λ = 2^{<κ} > κ` with `2^{2^ν} < 2^{2^{<κ}}` for all `ν < κ`; smaller `λ` are known |
| `r = 2`, `γ = 2`, both targets equal to a singular `κ` | settled for every `λ` (Corollary F(b)); new only where Theorem C is new (`cf κ ↛ (cf κ)^2_2`, `λ = 2^{<κ} > κ`, `2^{2^ν} < 2^{2^{<κ}}` for all `ν < κ`) |
| `r = 2`, ≥ 2 infinite targets, all singular, other cases | partial (Prop. 14, Corollary F); open in ZFC in general |
| `r = 2`, one singular target `κ`, `μ` finite colours, `μ` finite | easy: the hypothesis never holds (Lemma 4(b)) |
| same, `μ ≥ ℵ_0`, and `λ ≤ 2^μ` or `κ ≤ μ` | known tools: Theorem 13, cases 3–4 |
| same, `μ ≥ ℵ_0`, `cf κ ≤ 2^μ`, `λ = κ` | known: EHMR84 Cor. 25.7 (= Theorem 12) |
| same, `μ ≥ ℵ_0`: Theorem 13 case 6 and (a), (b) | easy from known results: EHMR84 Theorem 35.4 b)(ii) (contains Lemma 11) and Cor. 25.7 |
| same, `μ ≥ ℵ_0`, `cf κ ≤ 2^μ`, `κ > μ`, `max(κ, 2^μ) < λ ≤ σ(κ,μ)`, not case 6 | open in ZFC |
| same, `μ ≥ ℵ_0`, `cf κ > 2^μ`, `κ ≤ λ ≤ σ(κ,μ)` | independent of ZFC, relative to a supercompact cardinal: it fails in the model of `counterexample.md` (`κ = λ`, `μ = ω`) and holds if `V = L`. Contains #1218 = EHMR84 Problem 25.8, a question under GCH, which stays open |

## References

* [EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*, Acta
  Math. Acad. Sci. Hungar. 16 (1965) 93–196. Scan: https://users.renyi.hu/~p_erdos/1965-14.pdf
* [ErHa71] P. Erdős, A. Hajnal, *Unsolved problems in set theory*, Proc. Sympos. Pure Math.
  XIII Part I (1971) 17–48. Scan: https://users.renyi.hu/~p_erdos/1971-28.pdf
* [EHMR84] P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition
  relations for cardinals*, North-Holland / Akadémiai Kiadó 1984. Scan (MTA library,
  REAL-EOD): https://real-eod.mtak.hu/15973/ (PDF page = book page + 2).
* [EDM] B. Dushnik, E. W. Miller, *Partially ordered sets*, Amer. J. Math. 63 (1941); the
  relation `κ → (κ,ω)^2` is due to Erdős–Dushnik–Miller.
* [ER56] P. Erdős, R. Rado, *A partition calculus in set theory*, Bull. AMS 62 (1956)
  427–489.
* [HL10] A. Hajnal, J. A. Larson, *Partition relations*, in: M. Foreman, A. Kanamori (eds.),
  *Handbook of Set Theory*, Springer 2010 (Theorem 2.9, the Erdős–Rado theorem).
* [Jech] T. Jech, *Set Theory*, 3rd millennium ed., Springer 2003 (Hausdorff's formula,
  Ch. 5).
* [Ko25b] P. Komjáth, *The Erdős–Hajnal problem list*, Bull. Symb. Log. 31 (2025) 418–461
  (closed access; not read; cited through erdosproblems.com).
* erdosproblems.com/1167, /1218, /1219; Formal Conjectures `ErdosProblems/1167.lean`.
