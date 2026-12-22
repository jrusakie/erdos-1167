# Review 10: is the Lean project honest, and are its definitions the right ones?

An AI referee, working from the Lean sources and `proof.md` only (the other reviews, the research log and the submission texts were not read).
State of the repository: commit `32dc538`.

## Verdict

The Lean project is honest: no axioms, no tricks, official Mathlib, and the sources compile from scratch. `Statement` is the statement of
Formal Conjectures, word for word. The definitions of GCH, square, supercompactness and coherent sequences are the usual ones.

There is **one real defect in the chain for Theorem A**: the theorem `CoherentSeq.limit_cardinal` is trivially true as it is stated, for every
preorder in place of Magidor's forcing, so it does not give the field `lim` of `MagidorExtension`, and the inference in `proof.md` 5.3 is false for the `d`
that the theorem provides. The Lean *proof* does find a good `d`; the *statement* forgets it. The repair is one conjunct, and I checked that it compiles.
Theorem B is not affected.

## Findings

### F1 (SERIOUS, easy to repair): `limit_cardinal` has no content as stated

`LastModel.lean`, `Check.lean`, `proof.md` 5.3 (field `lim`). The conclusion is

    ∃ p' ≤ p, ∃ d : L, ∀ τ : Iio b → PName (C.Cnd ⊤) (Iio d), ∀ q ≤ p', ∃ r ≤ q, ∃ s : Iio d, ∀ j, ∀ r' ≤ r, ¬ (τ j).forces r' s

Let `d` be the least element of `L`. Then `Iio d` is empty, and there is no `PName P ∅` (the field `dense` would give an element of `∅`). So if `b` is not the least
element, there is no `τ`, and the statement holds vacuously. If `b` is the least element, `Iio b` is empty and any larger `d` works. I proved this in Lean:

```lean
theorem limit_cardinal_is_trivial {L P : Type u} [LinearOrder L] [Preorder P] (bot top : L) (hbot : ∀ a : L, bot ≤ a) (hne : bot < top) (b : L) (p : P) :
    ∃ p' ≤ p, ∃ d : L, ∀ τ : Iio b → PName P (Iio d), ∀ q ≤ p', ∃ r ≤ q, ∃ s : Iio d, ∀ j, ∀ r' ≤ r, ¬ (τ j).forces r' s := by
  rcases (hbot b).eq_or_lt with rfl | hb
  · exact ⟨p, le_rfl, top, fun τ q hq => ⟨q, le_rfl, ⟨bot, hne⟩, fun j => absurd j.2 (not_lt.2 (hbot _))⟩⟩
  · refine ⟨p, le_rfl, bot, fun τ => ?_⟩
    obtain ⟨-, -, s, -⟩ := (τ ⟨bot, hb⟩).dense p
    exact absurd s.2 (not_lt.2 (hbot _))
```

`proof.md` 5.3 concludes "there is no such function, that is, `|b| < |d|` in `W`". For `d = 0 < b` there is indeed no function from `b` onto `d`, but `|b| < |d|` is false.
The field `lim` is essential (without it `λ` could be collapsed to `χ`), and no other quoted theorem gives it.

*Repair (tested, three standard axioms).* Add `#(Iio b) < #(Iio d) ∧` after `∃ d : L,` in the statement, and in the proof replace `refine ⟨p', hp', d, fun τ q hq => ?_⟩` by
`refine ⟨p', hp', d, hJc.trans_lt (hd ▸ (cantor _).trans (Order.lt_succ _)), fun τ q hq => ?_⟩`. Then `d ≠ 0`, and the argument of 5.3 is correct
("since `d` is not empty, `|b| < |d|` in `W`"). Restate it in `Check.lean`, and correct the comments in `LastModel.lean` and `Check.lean`.

### F2 (MINOR): `Cond B #L` is not the same set in `V₀` and in `V`

`Cond` has a *total* function `val : B → Prop`; only its values on `dom` matter. `CohenExtension` mentions `Cond B #L` and `PName (Cond B #L) L`, and these types are computed in `V`.
There are new total functions in `V` (the generic one, for instance), so `Cond B λ` of `V` is a proper superset of `Cond B λ` of `V₀`. The names that `ground_step` gives in 4.4 (`step`) are
names over the forcing of `V₀`; they are not literally elements of `PName (Cond B #L) L` in `V`. `proof.md` 4.2 calls `Cond` "the set of all partial functions" and does not mention this.
It is harmless: every condition `q` of `V` is equivalent (`≤` in both directions) to the condition `q̄ ∈ V₀` with the same domain and `val` false outside, by (1). So let `q` force `b` if some condition
`p ≥ q` of `V₀` forces `b`. This is monotone, functional and dense. One sentence in 4.4 is enough. (`MagidorExtension` does not have this problem, since its `P` is a parameter.)

### F3 (NIT): stale remark on versions

`lakefile.toml` and `lean/README.md` say that Lean/Mathlib v4.34.1 are the versions of Formal Conjectures. This was true from 14 to 21 December 2026. The cited commit `e67fd72e` is exactly the upgrade to v4.36.0.
The two definitions are not affected.

### F4 (NIT): what Theorem B needs when it is read off from Lean

`proof.md` section 2 says without a condition that ZFC does not refute `Statement`. Read off from the Lean theorem, this needs a model of `V = L` with inaccessible cardinals (`L` of a model of (H) is one). Say so in section 3, or refer to the
ordinary proof in `positive.md`, as is done for Theorem A.

### F5 (NIT): the soundness reference is for Lean 3

Carneiro's *The type theory of Lean* (2019) treats Lean 3. The kernel of Lean 4 has some additions (eta for structures, literals, nested inductive types). Add a reference for Lean 4, for instance Carneiro's *Lean4Lean*.

## What was checked, and how

1. **Statement.** `Statement` and `cardinalPartitionRel` were compared by a script (up to white space) with Formal Conjectures at `e67fd72e` and at `main`: identical. The statement expresses the question: exponent `r + 1` on the left, cardinal addition `κ_α + 1`,
   `γ ≥ 2`, `κ_α > r`; "`#H = κ_α`" is equivalent to "`≥`". The counterexample `(λ, 3, 3, …)`, `r = 2`, `γ = ω` satisfies all side conditions.
2. **Theorem B from scratch.** In a file of my own I stated Theorem B with all definitions of the project unfolded to notions of Mathlib (GCH, square, the relation), and derived it from `statement_of_gch_of_square`. It compiles.
3. **Definitions.**
   * `GCH`, `Singular`, `IsLimPt`: standard; no junk values, because `ℵ₀ ≤ κ` is required.
   * `Square`: `C_t` is club in `t`, of type `≤ κ`, and coherent at its limit points, for all limit `t < κ⁺`. This follows from Jensen's formulation (also "`cf t < κ` implies type `< κ`"). At points of cofinality `ω` a cofinal `ω`-sequence is allowed.
     The definition is not contradictory for a trivial reason: `□_ω` holds by taking `ω`-sequences.
   * `Supercompact`: normal, fine, `λ`-complete ultrafilters on `P_λ(X)` for all `X : Type u`; standard. Proved in Lean: it fails for all finite `L` and for `ℵ₀`. So it is not trivially true; that it is satisfiable is the large cardinal hypothesis.
   * `StronglyCompact`: standard, and derived from `Supercompact`.
   * `CoherentSeq`: the usual coherence (`U(α,j)` is represented by `γ ↦ U(γ,j)` in the ultrapower by `U(α,i)`, `j < i`). `exists_coherentSeq` proves existence from `Supercompact` and `2^{#I} < λ`, and `main_V` uses it; so it is not a hidden hypothesis.
   * `Adm`, `Cnd`: a presentation of Magidor's forcing; `C.Cnd ⊤` is not empty (proved). The text needs only the properties that are proved in Lean, so nothing depends on the name.
   * `MagidorSystem` has strong fields (`pure_decision`, `no_new`, `generic`), but `CoherentSeq.system` constructs it. `CohenClass` is constructed by `CohenExtension.cohenClass`.
   * `PName`, `Val`, `Forces`, `IsFrame`, `SamePos`, `ForcesCaptures`, `HighCof`: they say what the comments say. By density, `Val` is not vacuous. `PName P S` is empty for empty `S`, which is the cause of F1.
   * `CohenExtension`, `MagidorExtension`: I compared each field with sections 4.4 and 5.3 and with the quoted theorem. `eval` and `step` are evaluations of `theorem_V` and `ground_step` and do not assume more. The only field that does not follow as claimed is `lim` (F1).
   * Universe levels: everything lives in one `Type u`; this agrees with the reading "sets of rank `< θ₀`".
4. **Ways to cheat.** A metaprogram went through all 1447 constants of the 34 modules: no axiom, no opaque constant, no `extern`, no `implemented_by`; the only unsafe ones are two auxiliary definitions of the compiler; all axioms together are `propext`, `Classical.choice`, `Quot.sound`;
   no name hides a name of the root namespace; the only non-private name outside `Erdos1167` is `Combinatorics.cardinalPartitionRel`. A text search found no `sorry`, macro, notation, local instance or metaprogram; `set_option` is used only for a linter.
5. **Compilation from the sources.** I compiled all 34 files and `Check.lean` into an empty directory, without the compiled files of the project: no errors, no `sorry`, the expected axioms.
6. **`Check.lean`** covers all twelve theorems that `proof.md` applies, and says what it says, except that the comment on `limit_cardinal` promises more than the statement gives (F1).
7. **Lake.** The manifest pins the official Mathlib at the commit of the tag `v4.34.1` (compared with the GitHub API). The other eight packages are those of Mathlib's own manifest at this tag. The local checkouts have no changes. `lakefile.toml` is ordinary.

## What was not checked

* The proofs in Lean were not read line by line (the kernel checks them), and I did not replay the compiled files with `leanchecker`.
* The theorems of Laver, Gödel and Jensen, the soundness of Lean, and the large cardinal hypothesis were taken as quoted.
* `counterexample.md`, `positive.md`, and the claims of novelty.
