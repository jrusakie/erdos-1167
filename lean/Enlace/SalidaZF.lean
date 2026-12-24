import Enlace.Salida
import FirstOrder.Controls
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-!
From a YesMetaZFC model to the original membership calculus.
Restrict the selector to *exactly* its required graph by Separation.
This point matters for the no-junk conjunct of functionOn.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open Erdos1167.FO.Controls
open OAI.PartitionConsistency.SetLanguage OAI.PartitionConsistency.Formula

variable {N : Structure.{0}}

theorem pair_iff {p x y : N.Domain} : IsOPair N.mem p x y ↔ KPair_d N p x y := by
  constructor
  · rintro ⟨a,b,ha,hb,hp⟩
    exact ⟨a,b,fun z => (ha z).trans (by simp),hb,hp⟩
  · rintro ⟨a,b,ha,hb,hp⟩
    exact ⟨a,b,fun z => (ha z).trans (by simp),hb,hp⟩

def goodPair : Old 2 := .ex (.ex ((.mem 2 0 : Old 4).conj ((.mem 3 2 : Old 4).conj
  (orderedPair 1 2 3))))

theorem restrict_selector (h : N.Models ZF) (A C : N.Domain) :
    ∃ B, ∀ p, N.mem p B ↔ N.mem p C ∧
      ∃ x y, N.mem x A ∧ N.mem y x ∧ IsOPair N.mem p x y := by
  obtain ⟨B,hB⟩ := (OAI.PartitionConsistency.SetLanguage.realize_separation _ goodPair).mp
    (separation_out h goodPair) (fun _ => A) C
  refine ⟨B,fun p => (hB p).trans (and_congr_right fun _ => ?_)⟩
  simp only [goodPair,Realize,realize_orderedPair]
  simp [Fin.snoc,Fin.castPred,Fin.castLT]

theorem choice_out (h : N.Models ZFC) : Realize N.mem Fin.elim0 AC := by
  have z := ZFC.models_zf_l h
  have k := ZF.modelsKP z
  refine (realize_AC _).mpr fun A hA => ?_
  obtain ⟨S,hS⟩ := KP.exists_union k A
  obtain ⟨C,hC⟩ := ZFC.selector_l h (kp_pair_l k) S
  obtain ⟨B,hB⟩ := restrict_selector z A C
  have choose (x : N.Domain) (hx : N.mem x A) :
      ∃ y, N.mem y x ∧ Edge N.mem B x y ∧ ∀ t, Edge N.mem B x t → t = y := by
    obtain ⟨y,hy,⟨p,hp,hpc⟩,hu⟩ :=
      hC x (fun y hy => (hS y).mpr ⟨x,hx,hy⟩) (hA x hx)
    have hxy : IsOPair N.mem p x y := pair_iff.mpr hp
    refine ⟨y,hy,⟨p,(hB p).mpr ⟨hpc,x,y,hx,hy,hxy⟩,hxy⟩,?_⟩
    rintro t ⟨q,hq,hqt⟩
    obtain ⟨hc,a,b,_,hb,he⟩ := (hB q).mp hq
    have e := kpair_injective_l N (pair_iff.mp hqt) (pair_iff.mp he)
    exact hu t (by rw [e.1,e.2]; exact hb) ⟨q,pair_iff.mp hqt,hc⟩
  refine ⟨B,⟨fun p hp => ?_,fun x hx => ?_⟩,fun x hx => ?_⟩
  · obtain ⟨_,x,y,hx,_,e⟩ := (hB p).mp hp
    exact ⟨x,y,hx,e⟩
  · obtain ⟨y,_,hy,hu⟩ := choose x hx
    exact ⟨y,hy,hu⟩
  · obtain ⟨y,hy,he,_⟩ := choose x hx
    exact ⟨y,he,hy⟩

theorem output_zf (z : N.Models ZF) :
    OAI.PartitionConsistency.Models N.mem OAI.PartitionConsistency.SetLanguage.ZF := by
  have k := ZF.modelsKP z
  intro φ h
  cases h with
  | extensionality => exact (realize_extensionality _).mpr z.1.eq_of_same_members
  | emptySet => exact (realize_emptySet _).mpr (KP.exists_empty k)
  | pairing => exact (realize_pairing _).mpr (KP.exists_pair k)
  | union => exact (realize_union _).mpr (KP.exists_union k)
  | powerSet => exact (realize_powerSet _).mpr (ZF.exists_powerSet z)
  | infinity =>
    obtain ⟨w,⟨o,he,ho⟩,hs⟩ := KP.exists_inductive k
    refine (realize_infinity _).mpr ⟨w,⟨o,ho,he⟩,fun x hx => ?_⟩
    obtain ⟨s,h,hw⟩ := hs x hx
    refine ⟨s,hw,fun a => (h a).trans (or_congr Iff.rfl ?_)⟩
    exact ⟨z.1.eq_of_same_members a x,fun e => e ▸ fun _ => Iff.rfl⟩
  | foundation =>
    refine (realize_foundation _).mpr fun x hx => ?_
    obtain ⟨y,hy,hm⟩ := KP.mem_minimal_exists_d k (set := x) hx
    exact ⟨y,hy,fun z hz hzx => hm z hzx hz⟩
  | separation p => exact separation_out z p
  | replacement p => exact replacement_out z p

theorem output (h : N.Models ZFC) : OAI.PartitionConsistency.Models N.mem
    (OAI.PartitionConsistency.SetLanguage.ZF ∪ {AC}) := by
  rintro φ (hφ | rfl)
  · exact output_zf (ZFC.models_zf_l h) φ hφ
  · exact choice_out h

abbrev produce (h : N.Models ZFC) : SetModel N.Domain := ⟨N.mem,output h⟩

end Puente.Enlace
