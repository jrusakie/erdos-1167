# Review 9: the passage from `V` to `W = V[G]` (proof.md, sections 5.1-5.4)

Independent AI referee. Read: `proof.md`; `MagidorExt`, `MainV`, `Coherent`, `Magidor`, `LastModel`, `TheoremA`, `Partition`,
`Basic` completely; the end of `MagidorPure` (`dense_decide`) and of `Pairs` (from `not_arrow_pairs`). The other notes were not read.

## Verdict

The result of this front is right, and one step has a real gap that is easy to repair. The Lean theorem `limit_cardinal`, as it is
**stated**, is vacuous: `d = 0` satisfies it, for every forcing notion. So the field `lim` (`λ` is a limit cardinal in `W`), which
everything after it needs, does not follow from the cited theorem. The **proof** of `limit_cardinal` produces a good `d`, so one more
conjunct in the statement closes the gap. I checked the repair in Lean. All other fields and hypotheses are correct.

## Finding 1 (SERIOUS, trivial to repair): `limit_cardinal` says nothing

Statement: for all `b`, `p` there are `p' ≤ p` and `d : L` such that for all `τ : Iio b → PName P (Iio d)` and all `q ≤ p'` there are
`r ≤ q` and `s < d` such that no `r' ≤ r` forces `s` for any `τ_j`.

Let `d` be the least element of `L`. Then `Iio d` is empty, and there is no `PName P ∅` (the field `dense` gives an element of `∅`).
If `b ≠ 0` there is no `τ`, and the statement holds with `p' = p`. If `b = 0`, every `d ≠ 0` works. No property of `P` is used.
This compiles, with the standard axioms only:

```lean
theorem limit_cardinal_trivial {L P : Type u} [LinearOrder L] [WellFoundedLT L] [Nontrivial L] [Preorder P] (b : L) (p : P) :
    ∃ p' ≤ p, ∃ d : L, ∀ τ : Iio b → PName P (Iio d), ∀ q ≤ p', ∃ r ≤ q, ∃ s : Iio d, ∀ j, ∀ r' ≤ r, ¬ (τ j).forces r' s := by
  obtain ⟨m, -, hm⟩ := (wellFounded_lt (α := L)).has_min univ ⟨b, trivial⟩
  have hm : ∀ x, m ≤ x := fun x => not_lt.1 (hm x trivial)
  refine ⟨p, le_rfl, ?_⟩
  by_cases hb : Nonempty (Iio b)
  · obtain ⟨j⟩ := hb
    refine ⟨m, fun τ q _ => ?_⟩
    obtain ⟨-, -, s, -⟩ := (τ j).dense q
    exact absurd s.2 (not_lt.2 (hm s))
  · obtain ⟨x, hx⟩ := exists_ne m
    exact ⟨x, fun τ q _ => ⟨q, le_rfl, ⟨m, lt_of_le_of_ne (hm x) hx.symm⟩, fun j => (hb ⟨j⟩).elim⟩⟩
```

It implies the exact statement of `CoherentSeq.limit_cardinal` (also compiled). It holds for a `P` that collapses `λ` to `ω`, so it
cannot imply that `λ` is a cardinal in the extension.

Where the text breaks: 5.3, `lim`, "So there is no such function, that is, `|b| < |d|` in `W`". For `d = 0 < b` there is no function
from `b` onto `d`, but `|b| > |d|`. The two are equivalent only if `d ≠ 0`, and neither the text nor the theorem says so.

Why it matters: `lim` gives `mk_Iio_lt`, `succ_lt`, `cof_eq` and `arrow`. Without it `λ` could be collapsed, and both relations are lost.

Repair (compiled): add the conjunct `#(Iio b) < #(Iio d)` after `∃ d : L`. In the existing proof `#(Iio d) = succ (2 ^ #(Iio a))` and
`#(Iio b) ≤ #(Iio a)`, so the only new line is

```lean
  refine ⟨p', hp', d, by rw [hd, Order.lt_succ_iff]; exact hJc.trans (cantor _).le, fun τ q hq => ?_⟩
```

`Check.lean` restates the theorem and needs the same change. In the text: "`|b| < |d|` in `V`, so `d ≠ 0`. If `|d| ≤ |b|` in `W`, there is a
function `f` in `W` from `b` onto `d`. ..."

## The other steps

**(2)** Correct. Monotone, functional (a condition `≤ p₀` is not incompatible with `p₀`) and dense: checked. `c ∈ V` by definability of
forcing. If `X ≠ ∅` then `S ≠ ∅`, so `s₀` exists.

**(3)** Correct; the text gives no proof. Take `r ∈ G` below `p` and `p'`; the set `{q ≤ r : q ∈ D} ∪ {q : q ⊥ r}` is in `V` and dense.
`D` need not be open.

**5.1** `P` is not empty (`(∅, L)` is a condition, the largest one). In `W`, `P` is the old set, not `C.Cnd ⊤` computed again; the structure
allows this, since `P` is an arbitrary preorder there.

**5.2** Correct.
* `f ∈ V`: `f = {(i,s) : (c i).Val p s}`; `Val` determines `s`, because names are dense.
* `μ`, `χ` are cardinals in `W`: a surjection from a smaller ordinal extends to a function `χ → χ`. Ordinals between `μ` and `χ` have size
  `μ` already in `V`. So `(μ⁺)^W = χ`.
* `P(μ)^W = P(μ)^V`, and `V` has a bijection of it with `χ`. So `2^μ = μ⁺` in `W`. `cf μ = ω`: a cofinal sequence is in `V`.
* `|K| ≤ 2^λ` in `W`: `K → P(λ)^V ⊆ P(λ)^W` is injective. This holds for `2^λ` computed in `W`, whatever its value is.

**5.3, field by field, read in `W`**

| Field | Follows from | Result |
|---|---|---|
| `dir` | filter | ok |
| `club_lt` | clauses 1, 2 of `exists_club`, and a common extension in `G` | ok |
| `club_onto`, `club_unbounded` | clauses 3, 4, and genericity | ok |
| `lim` | `limit_cardinal` | **gap, finding 1**; ok with the new conjunct |
| `eval`, first clause | (2) for `X = Finset K`, the same set in `V` and `W` | ok |
| `eval`, four points | `(c t).Val p n`, so `{q : q forces n}` is dense below `p`; (3) | ok |
| `eval`, `H` and `y` | the same below each `q ∈ G`, `q ≤ p`; injections of `V` are in `W` | ok |

`c t` is a `PName` also in `W`: the four clauses have only bounded quantifiers.

I also formalised this passage: the ambient universe plays `W`, "belongs to `V`" is an abstract predicate, and "`|b| ≤ |A|` in `V`" is an
abstract relation of which only upward absoluteness is assumed. From (2), (3) for a listed family of sets, `exists_club`, `theorem_V`
and the **strengthened** `limit_cardinal`, Lean builds the `MagidorExtension` with the given `G` (standard axioms only). The sets that
must belong to `V` are those named in the text. With the present `limit_cardinal` the case `d = 0 < b` stays open.

**Hypotheses of `not_statement` in `W`.** `e` is the identity (`Colour = Option (ULift ℕ)`). `L = λ` and `I = χ` are ordinals, so
well-foundedness is absolute. `hK`, `hμ`, `hcof`, `h2`: by 5.2. `hI`: `χ` is the cardinal `μ⁺` of `W`. `hIi`: initial segments of `χ` have size
`≤ μ`. That `λ` is a cardinal of `W` with `cf λ = χ` is not a hypothesis; Lean derives it from `lim` and `club`.

**5.4 against section 2.** `r = 2`, `γ = ω`, targets `λ, 3, 3, ...` (all `> 2`), and `λ+1 = λ`, `3+1 = 4`. The premise is obtained for `#K` and moved
to `2 ^ #L`, both computed in `W`, by `arrow_mono_left`. `λ` is singular in `W`, because `χ < λ`. The statement is about sets of rank `< θ₀`, and
`θ₀` is a strong limit above `2^λ` in `W`, so it has the same truth value there and in `W`.

## Small points

2. MINOR. Section 2 states Theorem A (and the title) under "a supercompact cardinal is consistent"; what this text proves needs (H), which is
   stronger in consistency strength (an inaccessible above gives a set model with a supercompact). State Theorem A under (H), and give
   the weaker hypothesis as a remark that depends on `counterexample.md`.
3. NIT. Table in section 3: "adds no functions on `χ`" is literally false (the club gives a new function `χ → λ`). Say "from `χ` to sets of size at most `2^χ`".
4. NIT. The quoted theorem gives only `¬ Statement`. The two displayed relations and "singular limit" are in its proof: cite `not_pairs`,
   `MagidorExtension.arrow` with `arrow_mono_left`, `cof_eq` and `succ_lt`.
5. NIT. 5.4 should name `e`, and say why `hI` and `hIi` hold; (3) deserves its one-line proof.

## Not checked

The passage `V₀ → V` (section 4) and the existence of the `CohenExtension`; the Lean proofs line by line (only statements, definitions and
printed axioms: `theorem_V`, `not_statement`, `dense_decide`, `limit_cardinal`, `exists_club` use the three standard ones); Carneiro's theorem;
the agreement of `Statement` with the current file of Formal Conjectures; `counterexample.md`; Theorem B. No full build was run.
