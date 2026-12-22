# What was changed after reviews 8–13

## Reviews 8–11

The four reviews are about commit `32dc538`. Each of them was followed by a second referee who tried to refute its findings. The changes in this table are in commit `640fde2`.

| Finding | Change |
|---|---|
| 9.1 and 10 (serious): the Lean theorem `limit_cardinal` was true for trivial reasons (`d = 0`), so it did not give that `λ` is a limit cardinal in `W` | The proof already had a good `d`. The theorem now says also `#(Iio b) < #(Iio d)`; one line of the proof changed. The argument in 5.3 uses `d ≠ 0` |
| 8.3, 9.2, 11.F1: the title assumes a supercompact cardinal, the proof assumed also inaccessible cardinals above it | The mathematics was changed. Lean now uses only that `λ` is `ℶ_ω(λ)⁺`-supercompact (`SupercompactUpTo`), and in 4.1 such a `λ` is chosen below a supercompact cardinal by reflection. The hypothesis is now "ZFC + there is a supercompact cardinal is consistent" |
| 8.1, 10, 11.NIT 1: in Lean a Cohen condition has irrelevant values outside its domain, so `V` has more conditions than `V₀` | Explained in 4.2; checked in Lean (`Passages.lift`) |
| 11.F2: Theorem B did not say in which model Lean is applied | Section 3: in `L_{θ₀}` |
| 8.2, 11.F3: the soundness theorem of Carneiro is about Lean 3 | Section 3 says what is proved there and what is not |
| 9.4: the two relations of Theorem A were only inside the proof | New theorem `MagidorExtension.relations` |
| 11.F4: the reports did not cover the new text | These reviews; section 9 of `proof.md` |
| 11.F5, F6, NIT 3–5: list of what is not in Lean, versions, definitions to read, names | Corrected in `README.md`, `lean/README.md`, `lakefile.toml`, `proof.md` |
| Small points about (2), (3), `HighCof`, frames, the table in section 3, the types in 4.5 and 5.4 | Corrected in `proof.md` |

**A control against the same kind of gap.** The serious finding was at the border between Lean and the text, where Lean did not look. The new file `lean/Erdos1167/Passages.lean` derives all fields of `CohenExtension` and `MagidorExtension` in Lean from
an explicit list of facts about the two extensions. (The part about `V → W` is based on the test file of review 9.)

## Reviews 12 and 13

Two new referees read the repaired version, commit `640fde2`. They found no false, circular or vacuous step. The changes below are in the commit that adds this section.

| Finding | Change |
|---|---|
| 12.1 (minor): Theorem B was stated for ZFC alone, but by the rule of section 3 the Lean theorem gives it below an inaccessible cardinal | Section 2 of `proof.md` and `README.md` say both things separately: what Lean gives (enough for the independence under (SC)), and that the proof in ZFC alone is `positive.md` |
| 12.2: the Lean theorem `directed_closed` was cited for `Ω`, which is above `θ₀` | Replaced by the one-line proof |
| 12.3: why the quantifiers of `φ(λ)` can be restricted to `V_η`; the two definitions of supercompactness | Reason added in 4.1; the equivalence is in the list of quoted theorems |
| 12.4: generic filters need a countable model | Said in 4.1 |
| 12.5: nobody said that Magidor's forcing is not empty | New Lean theorem `nonempty_cnd`; also `mk_cnd_top_le` (at most `2^λ` conditions), which 4.1 uses |
| 13.1, 13.2: `y ∉ t`, `\|t\| ≤ 2` and "both names" in 4.4; `q ≤ p` in 5.3 | Written out |
| 13.3, 13.4: the list of facts assumed in `Passages.lean` was not complete | Completed in section 3 and in the comments of the file |
| 13.5: what `Check.lean` prints; the two theorems of `Passages.lean` were not in it | Corrected; both are in it now |

## After that

One more referee read only the passages that were changed because of reviews 12 and 13. No error; four points of wording in sections 1, 2 and 3 of `proof.md`, all corrected (what Theorem B in Lean says literally, the list of the facts that are used, and that `positive.md` quotes facts from the literature).
The second referee of review 10 computed that the theorems depend on only one nested inductive type, `Lean.Syntax`. We repeated the computation for the present version (`lean/Dependencies.lean`) and use it in section 3.

A last referee read the text of the second submission as a judge would do, against the repository. No false step. Changed in this repository because of it: 3 points in `proof.md` (what `PName.Val` means, in 4.3; a letter with two meanings in 4.4; a reason for "GCH fails in `W`" in section 8), and `Check.lean` now prints the main definitions too.
