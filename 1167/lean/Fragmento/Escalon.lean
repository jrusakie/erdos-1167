import Fragmento.Distancia
import Fragmento.Separacion

/-!
Comparison in the same deductive system, with arbitrary finite
parameters. In particular the 18-power assumption cannot prove
existence at 27 powers unless it is inconsistent.
-/
namespace Erdos1167.Certificate.Finite
open Puente OAI.PartitionConsistency SetLanguage Formula
noncomputable section

theorem down {n d : ℕ} (e : n ≤ d) {M : Type} [SetModel M]
    (h : Realize (SetModel.E (M := M)) Fin.elim0 (Degree d)) :
    Realize (SetModel.E (M := M)) Fin.elim0 (Degree n) := by
  obtain ⟨k,u,v⟩ := (read d).mp h
  exact (read n).mpr ⟨k,u,fun A _ _ a => v A (a.trans (k.tower_mono e))⟩

theorem separate_degrees (n d : ℕ) (l : n+3 ≤ d) :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree n}) →
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree n} ∪ {(Degree d).neg}) := by
  intro h
  obtain ⟨M,j,_,k,p⟩ := (models n).mp h
  have v : ∃ (N : Type) (_ : SetModel N), Realize (SetModel.E (M := N)) Fin.elim0 (Degree n) ∧
      Realize (SetModel.E (M := N)) Fin.elim0 (Degree (n+3)).neg := by
    by_cases w : ∃ i : Ic M, PartialSC i (i.tower (n+3))
    · obtain ⟨X,z,b,e⟩ := Bounded.Slice.cut_degree w
      exact ⟨El X,⟨_,(Internal.zfc_iff _).mpr z⟩,b,e⟩
    exact ⟨M,j,(read n).mpr ⟨k,p⟩,fun u => w ((read _).mp u)⟩
  obtain ⟨N,i,r,g⟩ := v
  have ne := Internal.zfc_inhabited _ ((Internal.zfc_iff _).mp i.ax)
  apply consistent_of_model i.E
  rintro φ ((hz|hn)|hd)
  · exact i.ax _ hz
  · rw [Set.mem_singleton_iff.mp hn]; exact r
  rw [Set.mem_singleton_iff.mp hd]
  exact fun u => g (down (M := N) l u)

theorem not_higher (n d : ℕ) (l : n+3 ≤ d)
    (h : Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree n})) :
    ¬ Derives (SetLanguage.ZF ∪ {AC} ∪ {Degree n}) (Degree d) :=
  (consistent_add_neg_iff (Set.subset_union_left.trans Set.subset_union_left) _).mp
    (separate_degrees n d l h)

end
end Erdos1167.Certificate.Finite
