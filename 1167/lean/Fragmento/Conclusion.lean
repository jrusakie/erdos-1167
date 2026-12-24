import Fragmento.Sentencia
import Fragmento.Fallo
import Enlace.Positiva

/-! The supplementary consistency upper bound, with just one
normal fine measure. This proves no strictness result. -/
namespace Erdos1167.Certificate.Local
open OAI.PartitionConsistency Puente

theorem from_supercompact :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {SC}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Hyp}) := by
  intro h
  obtain ⟨M,q,E,hz,K,hs⟩ := Internal.supercompact_world.mp h
  let _ : SetModel M := ⟨E,(Internal.zfc_iff E).mpr hz⟩
  exact models.mpr ⟨M,q,E,hz,Bounded.ofSuper (M := M) hs⟩

theorem negative :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Hyp}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q.neg}) := by
  intro h
  obtain ⟨M,_,E,hz,hs⟩ := models.mp h
  let _ : SetModel M := ⟨E,(Internal.zfc_iff E).mpr hz⟩
  obtain ⟨k,b,u⟩ := Bounded.toBound (M := M) hs
  obtain ⟨N,m,c,w⟩ := Bounded.counter u
  exact Internal.negative_world.mpr ⟨N,c,m.E,(Internal.zfc_iff m.E).mp m.ax,Reading.fails w⟩

theorem joint :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Hyp}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q}) ∧
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q.neg}) :=
  fun h => ⟨positive_relative_consistency (weaken_consistency Set.subset_union_left h),negative h⟩

theorem independence :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Hyp}) →
      (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q) ∧
      (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q.neg) :=
  fun h => assemble (joint h).1 (joint h).2

end Erdos1167.Certificate.Local
