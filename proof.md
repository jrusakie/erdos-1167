# Erdős Problem #1167: partial results with proofs

Status tags: **[demostrado]** = proved here in full; **[citado]** = quoted from the literature
with a precise reference (statement number and page); **[heurístico]** = explanation only, not
used as a proof step. Each result also says whether it is **known** (with the source) or
**new here** (not found in EHR65, ErHa71 or EHMR84; see RESEARCH.md §2 for what was checked).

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
  - a colouring may be composed with any injection of colour sets.
* **NSU(λ, r, κ̄)** abbreviates: *if `λ ↛ (κ_α)^r_{α<γ}` then
  `2^λ ↛ (κ_α+1)^{r+1}_{α<γ}`* (cardinal addition, so `κ+1 = κ` for infinite `κ`).
  Problem #1167, as formalised in `erdos_1167` (Formal Conjectures), asks whether NSU holds
  for all `2 ≤ r < ω`, infinite `λ`, `γ ≥ 2` and `κ_α > r`. NSU is its contrapositive.
* Throughout, `F = {α : κ_α < ω}` is the set of *finite colours* and `n_α = κ_α` for
  `α ∈ F`. Since `κ_α > r`, every `n_α ≥ r+1`. "Target" means some `κ_α`.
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
  κ↛(λ_ξ)^{r−1}_{ξ<τ}. Then we have 2^κ↛(λ_ξ+1)^r_{ξ<τ} provided at least one of the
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
* **(C8)** [citado: EHR65 §13, pp. 118–124; statements 13.6 and 13.7 on p. 120]. Setting:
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

Context only (not used as proof steps): EHMR84 Corollary 25.5, p. 141: *"Let κ≥ω be such
that κ↛(κ)^2_2. Then 2^{<κ}↛(κ,4,4)^3, 2^{<κ}↛(κ,5)^3, and, furthermore, 2^{<κ}↛(κ,r+1)^r
for any r≥4"* (the book writes the weak power `2^{<κ} = Σ_{ρ<κ} 2^ρ` with an arc under `κ`).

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

**Corollary 3A (Sierpiński colouring)** [demostrado from Lemma 3; classical]. For infinite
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

## 2. `r = 2` with a regular infinite target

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

*Status.* Step 2 is (C4) a). Steps 3–4 cover exactly one infinite target, which is regular.
This case is not among (C4) a)–e), and (C5) leaves one extra colour. Step 4 absorbs that
colour, and step 3 shows that with finitely many finite colours the hypothesis is never
satisfied. Both steps are easy consequences of known results. We found no statement of this
case in the literature, but we do not claim it as a substantial new result.

## 3. Exponent 3 → 4 (`r = 3`)

**Theorem 6 (`2^κ ↛ (κ,5)^4` for singular `κ`, in ZFC).** For every singular cardinal `κ`:
`2^κ ↛ (κ, 5)^4`.

*Status.* **New here: a ZFC version of EHR65 Theorem 13.** EHR65 Theorem 13 (p. 128) reads
*"(∗) Let a > a′. Then a⁺ ↛ (a, 5)⁴"* (`a′ = cf a`; the mark (∗) means that the proof uses
GCH). The colouring below is EHR65's colouring (16), and steps 2 and 3 (Case 1) follow their
proof. The only place where they use GCH is Case 2 (p. 129): there they bound a set `Y` of
size `a` by `|Y| ≤ 2^{a_ϱ} = a_ϱ^+ < a`. Step 3 (Case 2) below replaces this bound by
Lemma 3, so no hypothesis on cardinal arithmetic is needed and the base is `2^κ`.

* EHMR84 Corollary 25.5 (with `r = 4`) gives `2^{<κ} ↛ (κ,5)^4` in ZFC. This is weaker than
  Theorem 6 when `2^{<κ} < 2^κ`, which happens whenever `2^{<κ}` is not attained (for example
  when `κ` is a strong limit). Indeed `cf(2^{<κ}) = cf κ ≤ κ` then, while `cf(2^κ) > κ` by
  König, so `2^{<κ} ≠ 2^κ`.
* We did not find the ZFC statement `2^κ ↛ (κ,5)^4` for all singular `κ` in EHR65, ErHa71
  or EHMR84. We read EHMR84 §§ 24, 25 and 40 and searched its OCR text layer for
  relations of the form `(κ, 5)^4`.
* The relation `2^κ ↛ (κ,5)^4` is the one needed in Theorem 9, step 9.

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
included so that Theorem 9 can be checked from EHR65 §13 alone.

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

> (★) exactly one target `κ := κ_{α_0}` is infinite; `κ` is singular; `γ` is finite;
> `λ = 2^{<κ} > κ`; and `2^ν < 2^{<κ}` for every `ν < κ`.

In (★), `κ` is not a strong limit. So NSU(λ, 3, κ̄) holds for all `λ` and `κ̄` whenever every
singular cardinal `κ` is a strong limit or has `2^{<κ}` attained (e.g. under GCH).

*Proof* [demostrado from C1, C3, C6, C7, Prop. 1, Lemma 2, Theorem 6, Prop. 7, Lemma 8].
1. By Prop. 1 assume all `κ_α ≤ λ`.
2. *Two or more infinite targets:* Prop. 7.
3. *Exactly one infinite target, and it is regular:* (C6) with `s = 4`.
4. *No infinite target:* if `γ` is finite, (C3) gives `λ → (κ_α)^3`, so the hypothesis
   fails; if `γ` is infinite, argue as in step 6.
5. From now on exactly one `κ_{α_0} = κ` is infinite and it is singular;
   `F = γ∖{α_0}`, and all `n_β ≥ 4`.
6. *(d) `F` infinite.*
   - Lemma 2 with `c = 8` frees `β_0,…,β_7 ∈ F`.
   - (C7) with `s = 4` gives a colouring of `[2^λ]^4` with 8 extra colours of target 5 and
     the colours `α ∉ {β_i}` with targets `κ_α+1`.
   - Send the 8 extra colours to `β_0,…,β_7`, whose targets are `n_{β_i}+1 ≥ 5`. This step
     does not use singularity.
7. *(e) `F` finite.* Lemma 8 (with `k = |F| ≥ 1`) gives `λ ≤ 2^{<κ}`.
8. *(e1) `λ ≤ 2^ν` for some infinite `ν < κ`.* By (C1) with `s = 3`,
   `2^ν ↛ (ν^+, 4)^3`.
   - By (C6) with `s = 4` and the regular target `ν^+`: `2^{2^ν} ↛ (ν^+, 5)^4`.
   - Hence `2^λ ↛ (ν^+, 5)^4`.
   - As `ν^+ < κ` (a singular `κ` is a limit) and some `β ∈ F` has `n_β+1 ≥ 5`, recolour
     to get `2^λ ↛ (κ_α+1)^4_{α<γ}`.
9. *(e2) `λ = κ`.* Theorem 6 and the same recolouring.
10. *What is left.*
    - If `λ < 2^{<κ} = sup_{ν<κ} 2^ν`, (e1) applies. If `2^{<κ}` is attained, as `2^ν`,
      (e1) applies. If `λ = κ`, (e2) applies.
    - What remains is exactly (★). If `κ` is a strong limit, `2^{<κ} = κ`, which is case
      (e2). ∎

*Status.*
* Steps 2–4 are known (EHMR84 Lemma 24.1 c), b), e)).
* Steps 5–10 treat the case that (C4) leaves open for `r = 3`: exactly one infinite target,
  and it is singular.
  - Step 6 is an easy combination of (C7) with Lemma 2.
  - Steps 7–10 are **new here** as a ZFC result. Their main new input is Theorem 6.
* Under GCH, every ingredient is already in EHR65: there `2^{<κ} = κ`, so Lemma 8 forces
  `λ = κ`, and step 9 can use EHR65 Theorem 13 instead of Theorem 6. ErHa71 (p. 20) says that
  under GCH their discussion of these relations is "almost complete". What is new is that
  the whole reduction works in ZFC, and that what remains is exactly (★).

**Proposition 10 ((★) is not vacuous).** Let `κ` be singular with `θ = cf κ`, and assume
`θ ↛ (θ, 4)^3`. This holds, for instance, whenever `θ` is a successor cardinal: then
`θ ≤ 2^ρ` with `θ = ρ^+`, and (C1) applies. Then `2^{<κ} ↛ (κ, 4)^3`.

Consequently, if also `2^{<κ} > κ` and `2^{<κ}` is not attained, the hypothesis of NSU holds
in configuration (★) with `λ = 2^{<κ}`, `γ = 2` and targets `(κ, 4)`. There NSU says
`2^{2^{<κ}} ↛ (κ, 5)^4`. For `κ = ℵ_{ω_1}` this is exactly relation (17) of EHMR84
Problem 40.6(ii) (p. 251), which the book lists as open; see Prop. 16(c).

*Status.* Essentially known. EHMR84 p. 251 states `2^{<ℵ_{ω_1}} ↛ (ℵ_{ω_1}, 4)^3` (from its
Lemma 40.5, under the assumptions of Problem 40.6(ii)). It then adds: *"(17) remains an open
problem despite the relation 2^{<ℵ_{ω_1}}↛(ℵ_{ω_1},4)^3, as the sequence ⟨ℵ_{ω_1},5⟩
satisfies (39.8), and so Lemma 40.1 with i=r−3 is not applicable."* The short ZFC proof
below, for every `κ` with `cf κ ↛ (cf κ, 4)^3`, is included so that Prop. 16(c) is
self-contained.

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

*Remarks on (★)* [heurístico, with citations].
* For `cf κ = ω`, the hypothesis of NSU in (★) is the failure of a Hajnal-type relation
  `2^{<κ} → (κ, n_1, …, n_k)^3`. For `κ = ℵ_ω`, `k = 1` and `n_1 = 4`, that relation is
  Hajnal's conjecture: EHMR84 Problem 22.2, restated on p. 142 and in Problem 40.6(i)(a);
  erdosproblems.com/1219 records it as open, citing Komjáth 2025.
* If such relations hold for all finite `k` and all `n_i ≥ 4`, then NSU holds vacuously in
  (★) for that `κ`.
* For `cf κ` a successor, Prop. 10 shows that (★) is a genuine open case, containing EHMR84
  Problem 40.6(ii).
* RESEARCH.md §4.5 explains why Theorem 6's argument does not reach `2^{2^{<κ}}`.

## 4. `r = 2` with singular targets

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
4. `μ` is infinite and `κ ≤ μ^+`;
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
* **New here:** using the ramification bound (Lemma 11) to reduce every `λ` to these cases.
  This gives case 6 and the consequences (a)–(c).
* ErHa71 (p. 20) call this configuration (`r = 2`, one singular target, all others finite)
  *"the most difficult case"*, adding *"we cannot prove the statement even assuming
  G.C.H."*. Theorem 13 settles it:
  - in ZFC for `κ = ℵ_ω` with countably many finite colours (b);
  - for every strong limit `κ` with `cf κ ≤ 2^μ` (a).
* Under GCH, (c) can also be obtained from EHR65 Theorem 14 (p. 129, the GCH version of
  Theorem 12) together with Lemma 11. The GCH cases with `cf κ > μ^+` include #1218.

**Proposition 14 (`r = 2`, several singular targets).** Let `r = 2`, `κ_α > 2`,
`κ_α ≤ λ`, and suppose at least two targets are infinite and all infinite targets are
singular. Let `κ*` be the least infinite target. NSU(λ, 2, κ̄) holds if:
* (i) `λ ≤ 2^ν` for some infinite `ν < κ*`; or
* (ii) `F` is infinite and `λ ≤ 2^{|F|}`; or
* (iii) `λ = κ_{α_1}` for some `α_1`, and `(cf λ)^+ ≤ κ_{α_0}` for some infinite target
  `α_0 ≠ α_1`.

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

The case left open by Proposition 14 contains EHMR84 Problem 40.4 (Prop. 16(b)).

**Proposition 15 (why stepping up `f` fails for singular targets).** Let `κ` be singular,
`θ = cf κ`, and `κ = ⊔_{i<θ} B_i` a partition into consecutive infinite intervals with
`|B_i| < κ`. Let `c_i = min B_i`. For `x < y` define:
* `f({x,y}) = 0` if `x, y` lie in the same block, or if `x = c_i` where `x ∈ B_i`,
  `y ∈ B_j`, `i < j`;
* `f({x,y}) = 1+i` otherwise, where `x ∈ B_i`.

Then:
1. `f` witnesses `κ ↛ (κ, (3)_θ)^2`;
2. the stepped-up colouring `F_f(x<_lex y<_lex z) = 0` if `f({d_1,d_2}) = 0`, and
   `(t, f({d_1,d_2}))` otherwise, has a 0-homogeneous set of size `κ`.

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
only works when `cf κ ≤ 2^μ`. [heurístico] Richer colourings, using η-patterns or
`≺`-orders, meet the same "comb" sets, because a triple sees only two comparable splitting
nodes. See RESEARCH.md §4.

**Proposition 16 (#1167 contains three problems left open in EHMR84).** If NSU holds in
every instance (a positive answer to #1167), then:
* (a) [EHMR84 Problem 25.8, p. 144; = erdosproblems #1218] under GCH,
  `ℵ_{β+1} ↛ (ℵ_β, (4)_{ℵ_0})^3` for `β = ω_{ω+1}`;
* (b) [EHMR84 Problem 40.4, p. 245, relation (7)]
  `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1}, ℵ_{ω_1})^3`;
* (c) [EHMR84 Problem 40.6(ii), p. 251, relation (17)]
  `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1}, 5)^4`.

EHMR84 asks (b) and (c) under extra hypotheses: `2^{<ℵ_{ω_1}} > ℵ_{ω_1}` and
`2^{2^{<ℵ_{ω_1}}} > 2^{2^{ℵ_α}}` for `α < ω_1`. A positive answer to #1167 gives them
outright.

*Proof* [demostrado from C1, C11, Cor. 3A, Prop. 10].
1. **(a)** Under GCH, (C11) gives `ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_{ℵ_0})^2`; call the witness
   `g`.
   - Let `κ = ℵ_β`, so `cf κ = ℵ_{ω+1}`. Write `κ = ⊔_{i<ω_{ω+1}} B_i` with `|B_i| < κ`.
   - Colour pairs inside a block `0`, and a pair in blocks `i ≠ j` by `g({i,j})`.
   - A 0-homogeneous set meets a `g`-0-homogeneous, hence bounded, set of blocks. So it
     has size `< κ`. A triangle of a non-zero colour lies in three distinct blocks, where
     `g` has none.
   - So `κ ↛ (κ,(3)_{ℵ_0})^2`. This is relation (16) on p. 144 of EHMR84, which the book
     derives from (15) via its Corollary 21.2. NSU with `λ = κ` and `r = 2`, together with
     `2^κ = κ^+`, gives the claim.
   - EHMR84 p. 144 adds: *"but Lemma 24.1 is not applicable here to deduce (14)"*. ErHa71
     (p. 20) states the same question as Problem 1 and points to it as the obstacle in
     "the most difficult case". So (a) was already known to be an instance of #1167.
2. **(b)** Let `κ = ℵ_{ω_1}` and `θ = ω_1`.
   - Corollary 3A with `ν = ℵ_0` gives `ω_1 ↛ (ω_1)^2_2`, since `ω_1 ≤ 2^{ℵ_0}`; call the
     witness `g`.
   - Cut `2^{<κ}` into the blocks `B_i` of Prop. 10 (`i < ω_1`).
   - Colour a pair inside `B_i` by the Sierpiński colouring of `2^{ℵ_i} ⊇ B_i`
     (Cor. 3A). Colour a pair in blocks `i ≠ j` by `g({i,j})`.
   - Let `H` be homogeneous. The blocks it meets form a `g`-homogeneous set, hence a
     countable and bounded one, and `|H ∩ B_i| ≤ ℵ_i`. So `|H| < ℵ_{ω_1}`.
   - Thus `2^{<ℵ_{ω_1}} ↛ (ℵ_{ω_1}, ℵ_{ω_1})^2` in ZFC, with `ℵ_{ω_1} ≤ 2^{<ℵ_{ω_1}}`. NSU
     with `r = 2` gives (7).
3. **(c)** Prop. 10 with `κ = ℵ_{ω_1}` (`ω_1` is a successor) gives
   `2^{<ℵ_{ω_1}} ↛ (ℵ_{ω_1}, 4)^3`. NSU with `r = 3` gives (17). ∎

EHMR84 (p. 251) also notes that *"(7) implies (17) in view of (25.3) in Theorem 25.1"*, so
(b) implies (c). For (b) the book explains (p. 246) why the analogous relation for `ℵ_ω`
follows from Shelah's Corollary 27.4, while for `ℵ_{ω_1}` it does not: there
`cf = ℵ_1` and `ℵ_1 ↛ (ℵ_1)^2_2`.

So a complete positive solution of #1167 would settle three problems posed in EHMR84:
* Problem 25.8 (= #1218; already EHR65 Problem 2 and ErHa71 Problem 1);
* Problems 40.4 and 40.6(ii).

We found no later solution of any of them, and #1218 is listed as open on
erdosproblems.com. [heurístico] A negative solution would need a model of a positive
relation, such as `2^{2^{<κ}} → (κ,5)^4`, or `ℵ_{β+1} → (ℵ_β,(4)_{ℵ_0})^3` under GCH. We
know of no method for producing such models (RESEARCH.md §4).

## 5. Summary of what is settled

| Case (all `κ_α ≤ λ`; otherwise Prop. 1) | Status |
|---|---|
| `r ≥ 4` | known: EHMR84 Lemma 24.1 d), e) |
| `r = 3`, ≥ 2 infinite targets | known: EHMR84 Lemma 24.1 c); reproved in Prop. 7 |
| `r = 3`, one infinite target, regular | known: EHMR84 Lemma 24.1 b) (= EHR65 5B) |
| `r = 3`, no infinite target | known: EHMR84 Lemma 24.1 e) |
| `r = 3`, one singular target, infinitely many finite colours | easy: (C7) + Lemma 2 (Theorem 9, step 6) |
| `r = 3`, one singular target, finitely many finite colours, not (★) | **new** in ZFC: Theorem 9, steps 7–10, via Theorem 6 (under GCH: EHR65 Thm 13 + Lemma 8) |
| `r = 3`, configuration (★) | open; not vacuous (Prop. 10); contains EHMR84 Problem 40.6(ii) |
| `r = 2`, no infinite target | known: EHMR84 Lemma 24.1 e) |
| `r = 2`, ≥ 2 infinite targets, one regular | known: EHMR84 Lemma 24.1 a) |
| `r = 2`, exactly one infinite target, regular | easy: (C5) + Lemmas 2, 4 (Theorem 5); not listed in (C4) |
| `r = 2`, one singular target `κ`, `μ` finite colours, `μ` finite | easy: the hypothesis never holds (Lemma 4(b)) |
| same, `μ ≥ ℵ_0`, and `λ ≤ 2^μ` or `κ ≤ μ^+` | known tools: Theorem 13, cases 3–4 |
| same, `μ ≥ ℵ_0`, `cf κ ≤ 2^μ`, `λ = κ` | known: EHMR84 Cor. 25.7 (= Theorem 12) |
| same, `μ ≥ ℵ_0`, `cf κ ≤ 2^μ`, `ν^μ < κ` for all `ν < κ` | **new**: Theorem 13, case 6 |
| same: `κ` strong limit with `cf κ ≤ 2^μ`; or `κ = ℵ_ω`, `μ = ℵ_0` (ZFC); or GCH and `cf κ ≤ μ^+` | **new** in ZFC: Theorem 13 (a), (b); (c) is essentially EHR65 Thm 14 |
| same, `μ ≥ ℵ_0`, `cf κ ≤ 2^μ`, `κ > μ^+`, `max(κ, 2^μ) < λ ≤ σ(κ,μ)`, not case 6 | open |
| same, `μ ≥ ℵ_0`, `cf κ > 2^μ`, `κ ≤ λ ≤ σ(κ,μ)` | open; contains #1218 = EHMR84 Problem 25.8 |
| `r = 2`, ≥ 2 infinite targets, all singular | partial (Prop. 14); contains EHMR84 Problem 40.4 |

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
* [Jech] T. Jech, *Set Theory*, 3rd millennium ed., Springer 2003 (Hausdorff's formula,
  Ch. 5).
* [Ko25b] P. Komjáth, *The Erdős–Hajnal problem list*, Bull. Symb. Log. 31 (2025) 418–461
  (not read; cited through erdosproblems.com).
* erdosproblems.com/1167, /1218, /1219; Formal Conjectures `ErdosProblems/1167.lean`.
