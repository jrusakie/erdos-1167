# Erdős Problem #1167: partial results with proofs

Status tags: **[demostrado]** = proved here in full; **[citado]** = quoted from the
literature with a precise reference; **[heurístico]** = explanation only, not used as a
proof step.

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
  `α ∈ F`. Since `κ_α > r`, every `n_α ≥ r+1`.
* **Lexicographic order.** For a well-ordered set `D`, `2^D` is the set of `x : D → {0,1}`.
  For `x ≠ y`, `δ(x,y) = min{d : x(d) ≠ y(d)}`, and `x <_lex y` iff `x(δ(x,y)) = 0`.
  - **Fact L** [demostrado; = EHR65 11.6(ii)]. If `x <_lex y <_lex z`, then
    `δ(x,y) ≠ δ(y,z)` and `δ(x,z) = min(δ(x,y), δ(y,z))`.
  - *Proof.* If `δ(x,y) = δ(y,z) = d`, then `x(d) = 0`, `y(d) = 1` and `y(d) = 0`, which is
    impossible. With `m = min(δ(x,y),δ(y,z))`, `x` and `z` agree below `m`. If
    `m = δ(x,y) < δ(y,z)`, then `z(m) = y(m) = 1 ≠ x(m)`. The other case is symmetric. ∎

### Cited results

* **(C1)** [citado: EHR65, Theorem 11, p. 124] For every infinite `a` and `3 ≤ s < ω`:
  `2^a ↛ (a^+, s+1)^s`.
* **(C2)** [citado: Erdős–Dushnik–Miller 1941] For every infinite cardinal `ν`:
  `ν → (ν, ω)^2`.
* **(C3)** [citado: Ramsey] For `k < ω`, every `k`-colouring of `[ω]^2` has an infinite
  homogeneous set.
* **(C4)** [citado: EHMR84, as summarised on erdosproblems.com/1167] NSU holds when:
  1. all `κ_α` are finite;
  2. `κ_0, κ_1` are infinite and `κ_0` is regular;
  3. `r ≥ 3` and `κ_0` is infinite and regular;
  4. `r ≥ 3` and `κ_0, κ_1` are infinite;
  5. `r ≥ 4` and `κ_0` is infinite.
* **(C5)** [citado: EHR65, Lemma 5E, p. 127] Let `a ≥ ℵ_0` and let `(b_ν)_{ν<m}` be
  cardinals, at least one of them infinite and regular. If `a ↛ (b_ν)^2_{ν<m}`, then
  `2^a ↛ (4, (b_ν+1)_{ν<m})^3`. The new colour has target 4. EHR write "b_ν = b_ν′"; their
  proof applies 13.7 to a set of size `b_0 ≥ ℵ_0`, so the regular target is infinite.
* **(C6)** [citado: EHR65, Lemma 5B, p. 125] Let `s ≥ 4`, `a ≥ ℵ_0`, `m ≥ 2`, and let
  some `b_ν` be infinite and regular. If `a ↛ (b_ν)^{s−1}_{ν<m}`, then
  `2^a ↛ (b_ν+1)^s_{ν<m}`.
* **(C7)** [citado: EHR65, Lemma 5D, p. 126] Let `s ≥ 4`, `a ≥ ℵ_0`, and
  `c_s = 2^{s−1}+2^{s−2}−4`. If `a ↛ (b_ν)^{s−1}_{ν<m}`, then
  `2^a ↛ ((s+1)_{c_s}, (b_ν+1)_{ν<m})^s`. For `s = 4`, `c_4 = 8`. No condition on the
  `b_ν`.
* **(C8)** [citado: EHR65 §13, pp. 118–124]. Setting:
  - `V = 2^D` with `D` well-ordered, and `≺` a well-ordering of `V`;
  - for `x ≺ y`, `η(x,y) = 0` if `x <_lex y` and `1` otherwise;
  - for `A = {x_0 ≺ … ≺ x_{s−1}}`, `η(A) = (η(x_0,x_1), …, η(x_{s−2},x_{s−1}))`;
  - `K_{t…t}` is the set of `A` with `η(A)` constant `t`, and `K = K_{0…0} ∪ K_{1…1}`;
  - `K_{010}` (for `s = 4`) is the set of `A` with `η(A) = (0,1,0)`; so
    `K_{010} ∩ K = ∅`.

  If `[X]^s ⊆ K_{t…t}`, the `≺`-enumeration of `X` is lex-increasing (`t = 0`) or
  lex-decreasing (`t = 1`), by transitivity.
  - **13.6(a)(ii)**: if `s ≥ 4`, `|X| ≥ s+1` and `[X]^s ⊆ K_{010} ∪ K`, then
    `[X]^s ⊆ K_{t…t}` for some `t`.
  - **13.7(c)**: if `s ≥ 4`, `|X| = b ≥ ℵ_0` and `[X]^s ∩ K_{010} = ∅`, then there are
    `X' ⊆ X` with `|X'| = b` and `t < 2` such that `[X']^s ⊆ K_{t…t}`.

## 1. Basic reductions

**Proposition 1 (size obstruction; literal reading)** [demostrado from C1].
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

## 2. `r = 2` with a regular infinite target

**Theorem 4.** Let `r = 2`, `λ ≥ ℵ_0`, `γ ≥ 2`, and `κ_α > 2` for all `α`. If some
`κ_α` is infinite and regular, then NSU(λ, 2, κ̄) holds.

*Proof* [demostrado from C2–C5 and Lemma 2].
1. If some `κ_α > λ`, apply Prop. 1. So let all `κ_α ≤ λ`, and let
   `I = {α : κ_α ≥ ℵ_0}`.
2. *`|I| ≥ 2`.* This is (C4)(2), with the regular infinite target as `κ_0` and any other
   infinite target as `κ_1`.
3. *`I = {α_0}`, `κ_{α_0}` regular, `F = γ∖{α_0}` finite.* Then `λ → (κ_α)^2_{α<γ}`, so
   the hypothesis of NSU fails.
   - Let `f : [λ]^2 → γ`. By (C2) applied to "`f = α_0`" versus "`f ≠ α_0`", either there
     is an `α_0`-homogeneous set of size `λ ≥ κ_{α_0}`, or there is an infinite `H` with
     `f''[H]^2 ⊆ F`.
   - In the second case, (C3) gives an infinite `f`-homogeneous `H' ⊆ H` of some colour
     `β ∈ F`, which contains one of size `n_β`.
4. *`I = {α_0}` and `F` infinite.*
   - Lemma 2 with `c = 1` gives `β ∈ F` and a colouring `f` witnessing
     `λ ↛ (κ_α)^2_{α≠β}`.
   - (C5), with the infinite regular target `κ_{α_0}`, gives
     `G : [2^λ]^3 → {∗} ∪ (γ∖{β})`. It has no `∗`-homogeneous set of size 4 and no
     `α`-homogeneous set of size `κ_α+1`.
   - Recolour `∗` as `β`. A `β`-homogeneous set of size `n_β+1 ≥ 4` would be
     `∗`-homogeneous of size `≥ 4`. ∎

*Remark.* (C4) does not list the case of exactly one infinite target that is regular.
Theorem 4 reduces `r = 2` to the case where every infinite target is singular.

## 3. Exponent 3 → 4 (`r = 3`)

**Theorem 5 (ZFC form of EHR65 Theorem 13).** For every singular cardinal `κ`:
`2^κ ↛ (κ, 5)^4`.

EHR65 prove `κ^+ ↛ (κ,5)^4` under GCH. Their proof bounds a tail by `2^{κ_ρ} < κ`. Here
the tail is bounded instead by the size `κ_ρ` of a single block (Lemma 3), so no
cardinal-arithmetic hypothesis is needed.

*Proof* [demostrado from C8, Fact L and Lemma 3].
1. **Setup.**
   - Let `θ = cf κ < κ` and fix a strictly increasing sequence `(κ_i)_{i<θ}` of infinite
     cardinals, cofinal in `κ`.
   - For `ν < κ` put `λ(ν) = min{i : |ν| < κ_i}`. It is non-decreasing in `ν`. So the
     *blocks* `C_i = λ^{-1}(i)` are intervals of ordinals with `|C_i| ≤ κ_i < κ`.
   - Let `V = 2^κ`, fix a well-ordering `≺` of `V`, and put `b(x,y) = λ(δ(x,y))`.
   - For `A = {x_0 ≺ x_1 ≺ x_2 ≺ x_3}` put `λ_j(A) = b(x_j, x_{j+1})` for `j < 3`.
   - Colour `A` with `1` if `A ∈ K_{010}`, or if `A ∈ K` and
     `λ_0(A) ≥ λ_1(A) < λ_2(A)`. Otherwise colour it `0`. Write `I_1, I_0` for the classes.
2. **No 1-homogeneous 5-set.** Let `[Z]^4 ⊆ I_1` with `|Z| = 5`.
   - `I_1 ⊆ K_{010} ∪ K`, so by 13.6(a)(ii) `[Z]^4 ⊆ K_{t…t} ⊆ K`. Every 4-subset is then
     in `I_1` by the second clause.
   - Write `Z = {z_0 ≺ … ≺ z_4}`. For `{z_0,…,z_3}`: `b(z_1,z_2) < b(z_2,z_3)`. For
     `{z_1,…,z_4}`: `b(z_1,z_2) ≥ b(z_2,z_3)`. Contradiction.
3. **No 0-homogeneous set of size `κ`.** Suppose `|X| = κ` and `[X]^4 ⊆ I_0`.
   - Then `[X]^4 ∩ K_{010} = ∅`. By 13.7(c) there is `X' ⊆ X` with `|X'| = κ` and
     `[X']^4 ⊆ K_{t…t}`.
   - Let `(x_ξ)_{ξ<κ}` be the `≺`-increasing enumeration of the first `κ` elements of
     `X'`. It is lex-monotone; replacing every `x` by `1−x` if needed (this preserves `δ`),
     assume it is lex-increasing.
   - Write `b(ξ,η) = b(x_ξ,x_η)` for `ξ < η`. By Fact L and monotonicity of `λ`,
     `b(ξ,ζ) = min(b(ξ,η), b(η,ζ))` for `ξ<η<ζ`.
   - Every 4-subset lies in `K ∖ I_1`, so:

     (★) for all `ξ<η<ζ<ϖ<κ`: if `b(ξ,η) ≥ b(η,ζ)` then `b(ζ,ϖ) ≤ b(η,ζ)`.

   - *Case 1: `b(ξ,η) < b(η,ζ)` for all `ξ<η<ζ`.*
     - Put `c(ξ) = b(ξ,ξ+1)`. If `ξ+1 = η`: `c(ξ) < c(ξ+1)`, using the triple
       `(ξ,ξ+1,ξ+2)`.
     - If `ξ+1 < η`: `c(ξ) < b(ξ+1,η)`, using `(ξ,ξ+1,η)`; and `b(ξ+1,η) < c(η)`, using
       `(ξ+1,η,η+1)`.
     - So `c : κ → θ` is strictly increasing, which is impossible since `θ < κ`.
   - *Case 2: there are `ξ_0<η_0<ζ_0` with `b(ξ_0,η_0) ≥ b(η_0,ζ_0)`.*
     - By (★), `b(ζ_0,ϖ) ≤ b(η_0,ζ_0)` for all `ϖ > ζ_0`.
     - Let `ρ* = min{b(η,ζ) : ζ_0 ≤ η < ζ < κ}`, attained at `(η_1, ζ_1)`.
     - There is `ξ_1 < η_1` with `b(ξ_1,η_1) ≥ ρ*`. If `η_1 > ζ_0`, take `ξ_1 = ζ_0`
       (minimality). If `η_1 = ζ_0`, take `ξ_1 = η_0`; then
       `b(η_0,ζ_0) ≥ b(ζ_0,ζ_1) = ρ*`.
     - By (★) for `(ξ_1,η_1,ζ_1,ϖ)` and minimality: `b(ζ_1,ϖ) = ρ*` for all `ϖ > ζ_1`.
     - For `ζ_1 < ζ < ϖ`, (★) for `(η_1,ζ_1,ζ,ϖ)` (where `ρ* ≥ ρ*`) and minimality give
       `b(ζ,ϖ) = ρ*`.
   - So the tail `T = {x_ζ : ζ_1 < ζ < κ}` has `|T| = κ` and all its pairwise `δ`'s lie in
     the single block `C_{ρ*}`.
   - All elements of `T` agree below `min C_{ρ*}`. The map `x ↦ x↾C_{ρ*}` is injective on
     `T` and preserves `<_lex`, since the first difference lies in `C_{ρ*}`.
   - Its image is a lex-well-ordered subset of `2^{C_{ρ*}}` of size `κ`. Lemma 3 gives
     `κ ≤ max(|C_{ρ*}|, ℵ_0) ≤ κ_{ρ*} < κ`. Contradiction. ∎

**Lemma 6 (ramification, exponent 3).** Let `κ ≥ ℵ_0`, `1 ≤ k < ω`, `n_1,…,n_k < ω`. If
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

**Theorem 7 (`r = 3`).** Let `λ ≥ ℵ_0`, `γ ≥ 2`, and `κ_α > 3` for all `α`. Then
NSU(λ, 3, κ̄) holds, except possibly when all of the following hold:

> (★) exactly one target `κ := κ_{α_0}` is infinite; `κ` is singular; `γ` is finite;
> `λ = 2^{<κ} > κ`; and `2^ν < 2^{<κ}` for every `ν < κ`.

In particular NSU(λ, 3, κ̄) holds whenever every singular `κ` is a strong limit or has
`2^{<κ}` attained (e.g. under GCH, where every singular cardinal is a strong limit). In (★),
`κ` is not a strong limit.

*Proof* [demostrado from C1, C4, C6, C7, Lemma 2, Theorem 5, Lemma 6].
1. By Prop. 1 assume all `κ_α ≤ λ`.
2. *Two or more infinite targets:* (C4)(4). *Exactly one infinite target, regular:*
   (C4)(3). *No infinite target:* (C4)(1).
3. Now exactly one `κ_{α_0} = κ` is infinite and it is singular; `F = γ∖{α_0}`, and all
   `n_β ≥ 4`.
4. *(d) `F` infinite.*
   - Lemma 2 with `c = 8` frees `β_0,…,β_7 ∈ F`.
   - (C7) with `s = 4` gives a colouring of `[2^λ]^4` with 8 extra colours of target 5 and
     the colours `α ∉ {β_i}` with targets `κ_α+1`.
   - Send the 8 extra colours to `β_0,…,β_7`, whose targets are `n_{β_i}+1 ≥ 5`. This step
     does not use singularity.
5. *(e) `F` finite.* Lemma 6 (with `k = |F| ≥ 1`) gives `λ ≤ 2^{<κ}`.
6. *(e1) `λ ≤ 2^ν` for some infinite `ν < κ`.* By (C1) with `s = 3`,
   `2^ν ↛ (ν^+, 4)^3`.
   - By (C6) with `s = 4` and the regular target `ν^+`: `2^{2^ν} ↛ (ν^+, 5)^4`.
   - Hence `2^λ ↛ (ν^+, 5)^4`.
   - As `ν^+ < κ` (a singular `κ` is a limit) and some `β ∈ F` has `n_β+1 ≥ 5`, recolour
     to get `2^λ ↛ (κ_α+1)^4_{α<γ}`.
7. *(e2) `λ = κ`.* Theorem 5 and the same recolouring.
8. *What is left.*
   - If `λ < 2^{<κ} = sup_{ν<κ} 2^ν`, (e1) applies. If `2^{<κ}` is attained, as `2^ν`, (e1)
     applies. If `λ = κ`, (e2) applies.
   - What remains is exactly (★). If `κ` is a strong limit, `2^{<κ} = κ`, which is case
     (e2). ∎

*Remark on (★)* [heurístico].
* In (★) the hypothesis of NSU says that a three-dimensional relation fails:
  `2^{<κ} ↛ (κ, n_1, …, n_k)^3`, where `2^{<κ}` is a non-attained supremum.
* For `κ = ℵ_ω`, `k = 1`, `n_1 = 4`, its failure is the negation of Hajnal's conjecture
  `Σ_k 2^{ℵ_{n_k}} → (ℵ_ω,4)^3`, recorded as open at erdosproblems #1219 and in Komjáth
  2025.
* So in (★) NSU holds vacuously if Hajnal-type conjectures hold. Otherwise it needs a
  relation of the form `2^{2^{<κ}} ↛ (κ,5)^4`.
* RESEARCH.md §4.5 explains why Theorem 5's argument does not reach it.

## 4. `r = 2` with singular targets

**Lemma 8 (ramification, exponent 2).** Let `μ ≥ ℵ_0`, let `κ > μ` be a limit cardinal,
and let `(n_α)_{α∈F'}` be finite with `|F'| ≤ μ`. If `λ ↛ (κ, (n_α)_{α∈F'})^2`, then
`λ ≤ σ(κ,μ) := sup{ν^μ : μ ≤ ν < κ}`.

*Proof* [demostrado from the same tree as Lemma 6].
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

**Theorem 9 (block product).** Let `κ` be singular and `μ ≥ ℵ_0` with `cf κ ≤ 2^μ`. Then
`2^κ ↛ (κ, (4)_μ)^3`.

*Proof* [demostrado from C1 and Fact L].
1. **Setup.**
   - Let `θ = cf κ`, and let `(κ_i)_{i<θ}` be strictly increasing infinite cardinals
     cofinal in `κ`, with `κ_i > sup_{j<i} κ_j`.
   - Let `C_i = {ν : sup_{j<i}κ_j ≤ ν < κ_i}` (ordinal intervals). They partition `κ` and
     `|C_i| = κ_i`. Write `λ(ν) = i` for `ν ∈ C_i`.
   - For `x ∈ V = 2^κ`, let `x_i = x↾C_i`.
2. **Ingredients.**
   - (C1) with `s = 3` gives `G_i : [2^{C_i}]^3 → 2` with no 0-homogeneous set of size
     `κ_i^+` and no 1-homogeneous 4-set. Transfer through any bijection
     `2^{C_i} ≅ 2^{κ_i}`; `G_i` need not respect `<_lex`.
   - Since `θ ≤ 2^μ`, fix an injection `ι : θ → 2^μ` and put
     `h({i,j}) = δ(ι(i), ι(j)) ∈ μ`. The colouring `h` has no monochromatic triangle: three
     distinct 0-1 sequences cannot pairwise first differ at the same place.
   - Colours: `0` (target `κ`), `a`, and `(t,ν)` for `t < 2`, `ν < μ`. That is `1+2μ = μ`
     colours of target 4.
3. **Definition.** For `x <_lex y <_lex z` let `d_1 = δ(x,y)`, `d_2 = δ(y,z)` (distinct by
   Fact L) and `b_j = λ(d_j)`.
   - *Same block* (`b_1 = b_2 = i`): `x,y,z` agree below `C_i`. Their restrictions
     `x_i, y_i, z_i` are pairwise distinct, since `δ(x,z) = min(d_1,d_2) ∈ C_i`. Put
     `F = 0` if `G_i({x_i,y_i,z_i}) = 0`, and `F = a` otherwise.
   - *Different blocks:* `F = (t, h({b_1,b_2}))`, where `t = 0` if `d_1 < d_2` and `t = 1`
     otherwise.
4. **No 0-homogeneous `Y` of size `κ`.** Let `|Y| ≥ 3` with `F ≡ 0`. Then every triple of
   `Y` is "same block".
   - In a same-block triple all three `δ`'s lie in one block: the two consecutive ones by
     definition, and the third is their minimum (Fact L).
   - Fix `x_0 ≠ x_1` in `Y` and let `i = λ(δ(x_0,x_1))`. For `u ∉ {x_0,x_1}`, the triple
     `{x_0,x_1,u}` gives `δ(x_0,u) ∈ C_i`. For `u,v ∉ {x_0}`, the triple `{x_0,u,v}`
     contains the pair `{x_0,u}`, so `δ(u,v) ∈ C_i`. So all `δ`'s of pairs of `Y` lie in
     `C_i`.
   - Hence `y ↦ y_i` is injective on `Y`, and its image is `G_i`-0-homogeneous. So
     `|Y| ≤ κ_i < κ`.
5. **No `a`-homogeneous 4-set.** The same argument gives a `G_i`-1-homogeneous 4-set,
   which does not exist.
6. **No `(t,ν)`-homogeneous 4-set.** Let `x_1 <_lex x_2 <_lex x_3 <_lex x_4` with
   `e_j = δ(x_j,x_{j+1})`.
   - The triples `{x_1,x_2,x_3}` and `{x_2,x_3,x_4}` have orientation `t`. So
     `e_1 < e_2 < e_3` (`t = 0`) or `e_1 > e_2 > e_3` (`t = 1`).
   - Case `t = 0`, by Fact L, the four triples have `δ`-pairs
     `(e_1,e_2), (e_2,e_3), (e_1,e_3), (e_1,e_2)`.
   - Case `t = 1`, they have `(e_1,e_2), (e_2,e_3), (e_1,e_3), (e_2,e_3)`.
   - Either way the blocks `λ(e_1), λ(e_2), λ(e_3)` are pairwise distinct, since every
     triple is "different blocks". They form an `h`-monochromatic triangle of colour `ν`,
     which is impossible. ∎

**Theorem 10 (`r = 2`, one singular infinite target).** Let `r = 2`, `γ ≥ 2`, `κ_α > 2`,
and suppose exactly one target `κ := κ_{α_0}` is infinite and it is singular. Let
`F = γ∖{α_0}` and `μ = |F|`. Then NSU(λ, 2, κ̄) holds in each of the following cases:

1. `μ` is finite;
2. `κ > λ`;
3. `μ` is infinite and `λ ≤ 2^μ`;
4. `μ` is infinite, `cf κ ≤ 2^μ`, and `ν^μ < κ` for all `ν < κ`.

In particular it holds:
* when `κ` is a strong limit with `cf κ ≤ 2^μ`, e.g. any strong limit `κ` of countable
  cofinality;
* in ZFC, for `κ = ℵ_ω` with countably many finite colours.

*Proof* [demostrado from Prop. 1, Lemma 8, Theorem 9, C2, C3].
1. *Case 2 is Prop. 1.*
2. *Case 1.* If `κ ≤ λ`, then `λ → (κ_α)^2` as in Theorem 4, case 3 (C2 + C3), so the
   hypothesis of NSU fails.
3. *Case 3.* Fix an injection `c : λ → 2^μ`. Colour `x <_lex y <_lex z` in `2^λ` by
   `(t, δ(c(d_1), c(d_2)))`, with `t, d_1, d_2` as in Theorem 9.
   - By step 6 of Theorem 9, a homogeneous 4-set would give three distinct elements of
     `2^μ` pairwise first differing at one place. Impossible.
   - So `2^λ ↛ (4)^3_{2×μ}`. Recolour the `2×μ ≅ μ` colours bijectively onto `F`; the
     targets satisfy `n_β+1 ≥ 4`.
4. *Case 4.*
   - If `λ ≤ 2^μ`, use case 3. If `κ > λ`, use case 2.
   - Otherwise Lemma 8 applies; `κ > μ` holds because `κ ≤ λ` and, by Erdős–Rado
     `(2^μ)^+ → (μ^+)^2_μ`, the hypothesis with `λ > 2^μ` gives a 0-homogeneous set of size
     `μ^+`, so `κ > μ^+`. It yields `λ ≤ σ(κ,μ) = κ`. So `λ = κ`.
   - Theorem 9 gives `2^κ ↛ (κ,(4)_μ)^3`. Recolour the `μ` colours of target 4 onto `F`.
5. *`κ = ℵ_ω`, `μ = ℵ_0`.*
   - If `2^{ℵ_0} < ℵ_ω`, then `ℵ_n^{ℵ_0} = ℵ_n·2^{ℵ_0} < ℵ_ω` (Hausdorff's formula), and
     `cf ℵ_ω = ℵ_0 ≤ 2^{ℵ_0}`: case 4.
   - If `2^{ℵ_0} ≥ ℵ_ω`, then `σ(ℵ_ω,ℵ_0) = sup_n ℵ_n^{ℵ_0} = 2^{ℵ_0}`, so Lemma 8 gives
     `λ ≤ 2^μ`: case 3. ∎

*Remarks.*
* Under GCH, cases 1–4 cover `cf κ ≤ μ^+`. This is the range of EHR65 Theorem 14
  (`c = (cf κ)^-`), so the new content is the ZFC proof: blocks of size `< κ` with
  Theorem 11 inside them replace GCH.
* If `cf κ > 2^μ`, any cross-block colouring of `[cf κ]^2` with `μ` colours must have a
  0-class, by Erdős–Rado. This is the #1218 situation; see Prop. 12.

**Proposition 11 (why stepping up `f` fails for singular targets).** Let `κ` be singular,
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
   - A 0-homogeneous set meeting blocks `i < j` contains only `c_i` from `B_i`. So it has
     size `≤ θ + |B_j| < κ`.
   - A triangle of colour `1+i` would need all three pairs to have smaller element in `B_i`
     and in different blocks. Impossible.
2. **Part 2.**
   - Let `y_{j,ν}` be the indicator function of `{c_j, ν}`, for `ν ∈ B_j∖{c_j}`, and
     `Y = {y_{j,ν}}`. Then `|Y| = Σ_j |B_j| = κ`.
   - For `j < j'`: `δ(y_{j,ν}, y_{j',ν'}) = c_j`. Within `Y_j`, `δ ∈ B_j`.
   - A triple meeting `Y_j` twice and `Y_{j'}` once has `δ`-pair `{d, c_{min(j,j')}}` with
     `d ∈ B_j`. This pair is in one block or has smaller element a spine point `c_{j'}`.
   - A triple meeting three `Y_j`'s has pair `{c_{j_1}, c_{j_2}}`. A triple inside one
     `Y_j` stays in `B_j`.
   - All these pairs have `f = 0`. ∎

So the naive transfer of `f` fails. Theorem 9 avoids it by not using `f` at all, which
only works when `cf κ ≤ 2^μ`. [heurístico] Richer colourings, using η-patterns or
`≺`-orders, meet the same "comb" sets, because a triple sees only two comparable splitting
nodes. See RESEARCH.md §4.

**Proposition 12 (#1167 contains #1218).** If #1167 has a positive answer, then under GCH
`ℵ_{β+1} ↛ (ℵ_β, (4)_{ℵ_0})^3` for `β = ω_{ω+1}`, i.e. #1218 has a positive answer.

*Proof* [demostrado from EHR65 (∗)Theorem 10, p. 117].
1. Under GCH, EHR65 Theorem 10 gives `ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_{ℵ_0})^2`; call the witness
   `g`.
2. Let `κ = ℵ_β`, so `cf κ = ℵ_{ω+1}`. Write `κ = ⊔_{i<ω_{ω+1}} B_i` with `|B_i| < κ`.
   Colour pairs inside a block `0`, and a pair in blocks `i ≠ j` by `g({i,j})`.
3. A 0-homogeneous set meets a `g`-0-homogeneous, hence bounded, set of blocks. So it has
   size `< κ`.
4. A triangle of a non-zero colour lies in three distinct blocks, where `g` has none.
5. So `κ ↛ (κ,(3)_{ℵ_0})^2`. A positive answer to #1167 (NSU with `λ = κ`, `r = 2`) and
   `2^κ = κ^+` give `ℵ_{β+1} ↛ (ℵ_β, (4)_{ℵ_0})^3`. ∎

## 5. Summary of what is settled

| Case (all `κ_α ≤ λ`; otherwise Prop. 1) | Status |
|---|---|
| `r ≥ 4` | EHMR84 |
| `r = 3`, ≥ 2 infinite targets / one regular / none | EHMR84 |
| `r = 3`, one singular target, infinitely many colours | **Theorem 7(d)** (new) |
| `r = 3`, one singular target, finitely many colours | **Theorem 7(e)** (new), except (★) |
| `r = 2`, some infinite target regular | EHMR84 + **Theorem 4** (new: single target) |
| `r = 2`, one singular target, finitely many colours | trivial (**Thm 10**, case 1) |
| `r = 2`, one singular target `κ`, `μ` colours, `λ ≤ 2^μ` | **Theorem 10**, case 3 |
| `r = 2`, one singular target, `cf κ ≤ 2^μ`, `ν^μ < κ` (`ν<κ`) | **Theorem 10**, case 4 (new; ZFC) |
| `r = 2`, one singular target, `cf κ > 2^μ` | open; contains #1218 (Prop. 12) |
| `r = 2`, one singular target, `σ(κ,μ) > κ`, `λ > κ` | open |
| `r = 2`, ≥ 2 infinite targets, all singular | open |
| `r = 3`, configuration (★) | open; tied to Hajnal's conjecture (#1219) |

## References

* [EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*, Acta
  Math. Acad. Sci. Hungar. 16 (1965) 93–196. Scan: https://users.renyi.hu/~p_erdos/1965-14.pdf
* [ErHa71] P. Erdős, A. Hajnal, *Unsolved problems in set theory*, Proc. Sympos. Pure Math.
  XIII Part I (1971) 17–48. Scan: https://users.renyi.hu/~p_erdos/1971-28.pdf
* [EHMR84] P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition
  relations for cardinals*, North-Holland 1984.
* [EDM] B. Dushnik, E. W. Miller, *Partially ordered sets*, Amer. J. Math. 63 (1941); the
  relation `κ → (κ,ω)^2` is due to Erdős–Dushnik–Miller.
* erdosproblems.com/1167, /1218, /1219; Formal Conjectures `ErdosProblems/1167.lean`.
