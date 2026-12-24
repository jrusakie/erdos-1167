import Fragmento.Grado
import Fragmento.Perfil
import Fragmento.Conclusion

/-!
The finite-degree upper bound. These are implications of syntactic
consistency for the very same theories and calculus as the five
main statements. The adjective 'finite' refers only to the length
of the tower of iterated powersets.
-/
namespace Erdos1167.Certificate.Finite
open OAI.PartitionConsistency Puente

theorem from_limit (n : ℕ) :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Local.Hyp}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Degree n}) := by
  intro h
  obtain ⟨M,q,E,hz,hs⟩ := Local.models.mp h
  let _ : SetModel M := ⟨E,(Internal.zfc_iff E).mpr hz⟩
  obtain ⟨k,b,u⟩ := Bounded.toBound (M := M) hs
  have v := Bounded.least_iff.mp ⟨b,u⟩
  exact (models n).mpr ⟨_,inferInstance,q,k,v.1,fun A _ _ s =>
    v.2 A (s.trans (k.tower_lt n).le)⟩

theorem from_supercompact (n : ℕ) :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {SC}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Degree n}) :=
  fun h => from_limit n (Local.from_supercompact h)

theorem profile (d : ℕ) (i : 17 ≤ d)
    (h : Consistent (SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Degree (d+1)})) :
    ∃ (M : Type) (_ : SetModel M) (_ : Countable M), Bounded.Finite.Profile False d M := by
  obtain ⟨M,_,_,k,v⟩ := (models (d+1)).mp h
  obtain ⟨N,_,_,s⟩ := Bounded.Finite.prepare v (b := False) False.elim
  exact Bounded.Finite.counter s i

theorem negative :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Degree 18}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q.neg}) := by
  intro h
  obtain ⟨V,m,c,w⟩ := profile 17 le_rfl h
  exact Internal.negative_world.mpr ⟨V,c,m.E,(Internal.zfc_iff m.E).mp m.ax,Reading.fails w.basic⟩

theorem joint :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Degree 18}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q}) ∧
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q.neg}) :=
  fun h => ⟨positive_relative_consistency (weaken_consistency Set.subset_union_left h),negative h⟩

theorem independence :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Degree 18}) →
      (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q) ∧
      (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q.neg) :=
  fun h => assemble (joint h).1 (joint h).2

end Erdos1167.Certificate.Finite
