import Fragmento.Separacion
import Enlace.Continuo

/-!
Relative consistency with failure of GCH. Given a supercompact one can
run the construction strictly below it and preserve the higher cardinal.
This last implication is one-sided over the stronger theory.
-/
namespace Erdos1167.Certificate.Finite
open Puente OAI.PartitionConsistency SetLanguage Formula
noncomputable section

theorem profile_high (d : ℕ) (j : 17 ≤ d)
    (h : Consistent (SetLanguage.ZF ∪ {AC} ∪ {SC})) :
    ∃ (M : Type) (_ : SetModel M) (_ : Countable M), Bounded.Finite.Profile True d M := by
  obtain ⟨M,_,E,hz,K,hs⟩ := Internal.supercompact_world.mp h
  let _ : SetModel M := ⟨E,(Internal.zfc_iff E).mpr hz⟩
  have v := internal_super (M := M) hs
  let k := Ic.card K
  have u : Bounded.Bound k k.beth :=
    ⟨v.uncountable,k.lt_beth,Ic.beth_limit v.uncountable.le,fun X _ => v.localMeasure X⟩
  obtain ⟨i,_,l,r⟩ := Bounded.Slice.unbounded u (d+1) _ u.uncountable
  have t : Bounded.Above True i := fun _ => ⟨k,v,l⟩
  obtain ⟨N,_,_,w⟩ := Bounded.Finite.prepare r t
  exact Bounded.Finite.counter w j

theorem no_gch :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree 18}) →
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {FO.Q.neg} ∪ {Enlace.CHall.neg}) := by
  intro h
  obtain ⟨M,m,_,p⟩ := profile 17 le_rfl h
  have ne := Internal.zfc_inhabited _ ((Internal.zfc_iff _).mp m.ax)
  apply consistent_of_model m.E
  rintro φ ((hz|hn)|hg)
  · exact m.ax _ hz
  · rw [Set.mem_singleton_iff.mp hn]; exact Reading.failure p.basic
  rw [Set.mem_singleton_iff.mp hg]
  exact fun g => p.gap (by decide) (Enlace.continuum g)

theorem retained :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {SC}) →
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {SC} ∪ {FO.Q.neg} ∪ {Enlace.CHall.neg}) := by
  intro h
  obtain ⟨M,m,_,p⟩ := profile_high 17 le_rfl h
  have ne := Internal.zfc_inhabited _ ((Internal.zfc_iff _).mp m.ax)
  apply consistent_of_model m.E
  rintro φ (((hz|hs)|hn)|hg)
  · exact m.ax _ hz
  · rw [Set.mem_singleton_iff.mp hs]
    obtain ⟨_,_,_,_,_,_,_,_,t,_⟩ := p
    obtain ⟨Ω,s,_⟩ := t trivial
    exact (Internal.sc_iff _).mpr ⟨Ω.set,Bounded.super_realized s⟩
  · rw [Set.mem_singleton_iff.mp hn]; exact Reading.failure p.basic
  rw [Set.mem_singleton_iff.mp hg]
  exact fun g => p.gap (by decide) (Enlace.continuum g)

theorem not_forced (h : Consistent (SetLanguage.ZF ∪ {AC} ∪ {SC})) :
    ¬ Derives (SetLanguage.ZF ∪ {AC} ∪ {SC}) FO.Q :=
  (consistent_add_neg_iff (Set.subset_union_left.trans Set.subset_union_left) _).mp
    (weaken_consistency Set.subset_union_left (retained h))

end
end Erdos1167.Certificate.Finite
