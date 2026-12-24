import Fragmento.Minimo
import Fragmento.Final

/-!
Strict non-implication in the object calculus under the consistency
of the finite starting theory. This theorem concerns existence of
models and derivations of specific sentences, not an internalized
Gödel sentence or a primitive recursive proof translator.
-/
namespace Erdos1167.Certificate.Finite
open Puente OAI.PartitionConsistency SetLanguage Formula
noncomputable section

theorem separation (n : ℕ) :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree n}) →
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree n} ∪ {Local.Hyp.neg} ∪ {SC.neg}) := by
  intro h
  obtain ⟨M,j,c,k,a⟩ := (models n).mp h
  have v : ∃ (N : Type) (_ : SetModel N), Realize (SetModel.E (M := N)) Fin.elim0 (Degree n) ∧
      Realize (SetModel.E (M := N)) Fin.elim0 Local.Hyp.neg := by
    by_cases w : Local.Holds j.E
    · obtain ⟨Y,g,b,e⟩ := Bounded.Slice.truncate (M := M) w n
      exact ⟨El Y,⟨_,(Internal.zfc_iff _).mpr g⟩,b,e⟩
    exact ⟨M,j,(read n).mpr ⟨k,a⟩,fun l => w ((Local.read _).mp l)⟩
  obtain ⟨N,i,d,e⟩ := v
  have ne := Internal.zfc_inhabited _ ((Internal.zfc_iff _).mp i.ax)
  apply consistent_of_model i.E
  rintro φ (((hz|hd)|hl)|hs)
  · exact i.ax _ hz
  · rw [Set.mem_singleton_iff.mp hd]; exact d
  · rw [Set.mem_singleton_iff.mp hl]; exact e
  · rw [Set.mem_singleton_iff.mp hs]
    intro q
    obtain ⟨K,v⟩ := (Internal.sc_iff _).mp q
    exact e ((Local.read _).mpr (Bounded.ofSuper (M := N) v))

theorem nonimplication (n : ℕ)
    (h : Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree n})) :
    (¬ Derives (SetLanguage.ZF ∪ {AC} ∪ {Degree n}) Local.Hyp) ∧
    (¬ Derives (SetLanguage.ZF ∪ {AC} ∪ {Degree n}) SC) := by
  have z : SetLanguage.ZF ⊆ SetLanguage.ZF ∪ {AC} ∪ {Degree n} :=
    Set.subset_union_left.trans Set.subset_union_left
  have v := separation _ h
  refine ⟨(consistent_add_neg_iff z _).mp (weaken_consistency Set.subset_union_left v),?_⟩
  apply (consistent_add_neg_iff z _).mp
  exact weaken_consistency (Set.union_subset_union_left _ Set.subset_union_left) v

end
end Erdos1167.Certificate.Finite

