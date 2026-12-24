import FirstOrder.Pull
import FirstOrder.NotQ
import FirstOrder.Reading
import Erdos1167.MainB
import OAI.SetTheory.PartitionConsistency.Logic.Completeness

/-!
# Problem 1167 and provability in ZFC

`Q` is the statement of problem 1167 as a sentence of first-order set theory, and `Derives` is a proof calculus for first-order logic. The conclusions of `not_provable` and
`not_refutable` are statements about finite proofs; they do not mention models, forcing or large cardinals.

* `faithful`: read in the universe of sets, `Q` is the statement `erdos_1167` of Formal Conjectures (`Erdos1167.Statement`).
* `not_provable`: if `CohenSupercompact` holds, then ZFC does not prove `Q`.
* `exists_model`: if `CohenSupercompact` holds, then a countable model of ZFC violates `Q`. No proof calculus occurs in this statement; the proof uses the completeness theorem.
* `not_refutable`: if GCH holds, and `Square κ` for all singular cardinals `κ`, then ZFC does not refute `Q`.

What has to be read to trust the first-order part: `Formula`, `Realize`, `Derives` (`vendor/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean`), `SetLanguage.ZF`, `SetLanguage.AC`
(`.../Logic/SetLanguage.lean`), and the sentence `Q` (`FirstOrder/Sentence.lean`).
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open Cardinal
universe u

namespace Erdos1167.FO
open Fm

/-- The hypothesis of `not_provable`. There are sets `K`, `L`, `B` such that the closed formula `PhiV K L B D` is true, and `#L` is supercompact up to `(ℶ_ω(#L))⁺`.
Let `L` be a well-order whose size `lam` is regular, uncountable and a strong limit, and whose proper initial segments are smaller. By `forced_PhiV`, for `K = B = cohenW lam 3` and
certain `D` this formula is forced by the partial functions from `B` to `2` of size less than `lam`. Section 3 of the paper shows that it
holds in such a Cohen extension, if there is a supercompact cardinal. -/
def CohenSupercompact : Prop :=
  ∃ (K L B : Type u) (_ : LinearOrder K) (_ : LinearOrder L) (D : Systems K L B), (PhiV K L B D).Holds ∧ SupercompactUpTo (Order.succ (bethOmega #L)) L

/-- Let `L` be a well-order and `#K ≤ 2 ^ #L`. If every condition of some nonempty preorder forces `PhiW K L`, then ZFC together with the negation of problem 1167 is consistent. -/
theorem consistent_of_forced {P K L : Type u} [Preorder P] [Nonempty P] [LinearOrder L] [WellFoundedLT L] (hKL : #K ≤ 2 ^ #L) (h : (PhiW K L).Forced P) :
    Consistent (Erdos1176.Sent.ZFC ∪ {Q.neg}) := by
  refine (Erdos1176.Force.sys (Topped P)).consistent_of_forces ⊤ ?_
  rintro φ (h' | h')
  · exact Erdos1176.Force.forces_ZFC ⊤ φ h'
  · rw [Set.mem_singleton_iff.1 h']
    exact forces_not_Q hKL (forced_topped h) ⊤

/-- **ZFC together with the negation of problem 1167 is consistent**, if `CohenSupercompact` holds. -/
theorem consistent_not_Q (h : CohenSupercompact.{u}) : Consistent (SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Q.neg}) := by
  obtain ⟨K, L, B, _, _, D, hD, hsc⟩ := h
  have : WellFoundedLT L := wf_of_holds hD.2.1
  obtain ⟨-, -, -, hKL, -, μ, -, -, -, -, C, hne, -, hW⟩ := exists_forced_PhiW_full hD hsc
  exact consistent_of_forced hKL hW

theorem not_derives_of_consistent {T : Theory} {φ : Sentence} (h : Consistent (T ∪ {φ.neg})) : ¬ Derives T φ := by
  intro h'
  refine h 0 ?_
  have hid : ∀ T : Theory, T.at 0 = T := fun T => by
    have : (Fin.elim0 : Fin 0 → Fin 0) = id := funext fun i => i.elim0
    simp only [Theory.at, this]
    ext φ
    simp [Formula.rename_id]
  rw [hid]
  exact .impE (.hyp (Or.inr rfl)) (.weaken Set.subset_union_left h')

/-- **1. Not provable.** If `CohenSupercompact` holds, then no first-order proof from the axioms of ZFC has the conclusion `Q`. -/
theorem not_provable (h : CohenSupercompact.{u}) : ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Q := not_derives_of_consistent (consistent_not_Q h)

/-- **2. `Q` is problem 1167.** Read in the universe of sets, `Q` is the statement of Formal Conjectures. -/
theorem faithful : Realize ZFUniverse.E.{u} Fin.elim0 Q ↔ Statement.{u} := realize_Q_iff_statement

/-- **3. A model.** If `CohenSupercompact` holds, there is a countable structure in which all axioms of ZFC hold and `Q` fails. -/
theorem exists_model (h : CohenSupercompact.{u}) : ∃ (M : Type) (_ : Countable M) (E : M → M → Prop),
    (∀ φ ∈ SetLanguage.ZF ∪ {SetLanguage.AC}, Realize E Fin.elim0 φ) ∧ ¬ Realize E Fin.elim0 Q := by
  obtain ⟨M, -, hM, E, hE⟩ := (Completeness.consistent_iff_has_countable_model _).mp (consistent_not_Q h)
  exact ⟨M, hM, E, fun φ hφ => hE φ (Or.inl hφ), hE Q.neg (Or.inr rfl)⟩

/-- **4. Not refutable.** If GCH holds, and `Square κ` for all singular `κ` (by `Textbook.square_of_jensen` this follows from Jensen's `□_κ`), then no first-order proof from the axioms of ZFC has the conclusion `Q.neg`. -/
theorem not_refutable (hG : GCH.{u}) (hsq : ∀ κ : Cardinal.{u}, Singular κ → Square κ) : ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Q.neg := by
  intro h
  exact h.sound ZFUniverse.E.{u} Fin.elim0 ZFUniverse.models_ZFC (faithful.2 (statement_of_gch_of_square hG hsq))

end Erdos1167.FO
