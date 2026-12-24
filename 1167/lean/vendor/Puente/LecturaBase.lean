/- Adapted for #1167 from jrusakie/erdos-1176, revision aebbeadb3e40f85d37f23c5462c4382b608ce089.
   Original lean/Puente/LecturaQ.lean, Apache 2.0. Audit development (Claude Opus 5.6).
   Only general set-theoretic material retained. Imports use the shared
   membership language and omit the problem-specific graph argument. -/
import Puente.Traduccion

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

section
variable {N : Type} [SetModel N] {n : ℕ} (v : Fin n → N)

/-- The set `f` is a map from `D` to `R`. -/
structure IsMap (f D R : N) : Prop where
  dom : ∀ p, p ε f → ∃ x y, x ε D ∧ p = pr x y
  tot : ∀ x, x ε D → ∃ y, pr x y ε f ∧ ∀ z, pr x z ε f → z = y
  ran : ∀ x y, x ε D → pr x y ε f → y ε R

theorem IsMap.uniq {f D R x y z : N} (h : IsMap f D R) (hx : x ε D) (h1 : pr x y ε f) (h2 : pr x z ε f) : y = z := by
  obtain ⟨w, _, hw⟩ := h.tot x hx
  rw [hw y h1, hw z h2]

theorem rd_mapsTo' (f d r : Fin n) : Realize SetModel.E v (mapsTo f d r) ↔ IsMap (v f) (v d) (v r) := by
  simp only [rd_mapsTo, rd_functionOn, isPr_iff, exists_eq_right]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem rd_empty' (a : Fin n) : Realize SetModel.E v (SetLanguage.empty a) ↔ v a = emp := by
  rw [rd_empty]
  exact ⟨fun h => set_ext fun x => ⟨fun h' => (h x h').elim, fun h' => (not_mem_emp x h').elim⟩,
    fun h x => h ▸ not_mem_emp x⟩

theorem rd_successor' (b a : Fin n) : Realize SetModel.E v (successor b a) ↔ v b = suc (v a) := by
  rw [rd_successor]
  exact ⟨fun h => set_ext fun x => (h x).trans mem_suc.symm, fun h x => h ▸ mem_suc⟩

theorem rd_unorderedPair' (p x y : Fin n) : Realize SetModel.E v (unorderedPair p x y) ↔ v p = upair (v x) (v y) := by
  rw [rd_unorderedPair]; exact eq_upair_iff.symm

theorem rd_inductive (z : Fin n) : Realize SetModel.E v (inductive' z) ↔ IsInd (v z) := by
  simp only [inductive', realize_rename, Realize, rd_bEx, rd_bAll, rd_empty', rd_successor']
  simp [Fin.snoc, Fin.castPred, Fin.castLT, IsInd]

theorem rd_isOmega (w : Fin n) : Realize SetModel.E v (isOmega w) ↔ v w = omega N := by
  simp only [isOmega, realize_rename, Realize, rd_inductive, rd_subset]
  simp only [Fin.snoc, Fin.castPred, Fin.castLT, Function.comp]
  simp only [Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, lt_self_iff_false, dite_false, dite_true, zero_lt_one,
    Fin.zero_eta, cast_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact set_ext fun x => ⟨h2 _ isInd_omega x, fun hx => mem_omega.1 hx _ h1⟩
  · intro h
    rw [h]
    exact ⟨isInd_omega, fun z hz x hx => mem_omega.1 hx z hz⟩

/-- There is an injection from `a` into `b`. -/
def Inj (a b : N) : Prop := ∃ f, IsMap f a b ∧ ∀ x y z, x ε a → y ε a → pr x z ε f → pr y z ε f → x = y

theorem rd_injects (a b : Fin n) : Realize SetModel.E v (injects a b) ↔ Inj (v a) (v b) := by
  simp only [injects, realize_rename, Realize, rd_injection, rd_mapsTo', isPr_iff, exists_eq_right]
  rfl

end
end Puente
