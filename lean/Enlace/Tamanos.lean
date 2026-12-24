import Enlace.Constructible
import Certificado.Sucesor
import Certificado.Particion

/-!
Comparison between the graph conventions of the Jensen library and
the #1167 membership language. In each direction we check all the
edges, including the exact domain and the no-junk requirement.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.Jensen.Square
open Erdos1167.FO.Controls
noncomputable section

variable {M : Type} [SetModel M] {p f x y a b : M}
local notation "E" => (SetModel.E (M := M))
local notation "I" => (pairs (input M))

theorem codes : (I).Codes p x y ↔ IsOPair E p x y := (pair_iff (N := S M)).symm

theorem member : (S M).PairMember I x y f ↔ Edge E f x y :=
  ⟨fun ⟨p,h,e⟩ => ⟨p,e,codes.mp h⟩,fun ⟨p,e,h⟩ => ⟨p,codes.mpr h,e⟩⟩

theorem function_iff : (S M).IsSetFunctionFromTo I f a b ↔
    FunOn E f a ∧ ∀ x y, x ε a → Edge E f x y → y ε b := by
  constructor
  · rintro ⟨⟨rel,unq⟩,dom,tot⟩
    refine ⟨⟨fun p hp => ?_,fun x hx => ?_⟩,fun x y hx hy => ?_⟩
    · obtain ⟨x,y,h⟩ := rel p hp
      exact ⟨x,y,(dom x).mpr ⟨y,p,h,hp⟩,codes.mp h⟩
    · obtain ⟨y,hy⟩ := (dom x).mp hx
      exact ⟨y,member.mp hy,fun z hz => unq x z y (member.mpr hz) hy⟩
    · obtain ⟨z,hz,h⟩ := tot x hx
      exact (unq x z y h (member.mpr hy)) ▸ hz
  · rintro ⟨⟨rel,unq⟩,tot⟩
    have dom : ∀ x : M, x ε a ↔ ∃ y : M, (S M).PairMember I x y f := by
      intro x
      constructor
      · intro hx
        obtain ⟨y,hy,_⟩ := unq x hx
        exact ⟨y,member.mpr hy⟩
      · rintro ⟨y,p,h,hp⟩
        obtain ⟨z,w,hz,he⟩ := rel p hp
        have eq := pr_inj.mp ((Reading.opair.mp (codes.mp h)).symm.trans (Reading.opair.mp he))
        exact eq.1.symm ▸ hz
    refine ⟨⟨fun p hp => ?_,fun x y z hy hz => ?_⟩,dom,fun x hx => ?_⟩
    · obtain ⟨x,y,_,h⟩ := rel p hp
      exact ⟨x,y,codes.mpr h⟩
    · obtain ⟨w,_,h⟩ := unq x ((dom x).mpr ⟨y,hy⟩)
      exact (h y (member.mp hy)).trans (h z (member.mp hz)).symm
    · obtain ⟨y,hy,_⟩ := unq x hx
      exact ⟨y,tot _ _ hx hy,member.mpr hy⟩

theorem injection_iff : (S M).IsSetInjectionFromTo I f a b ↔ IsInj E f a b := by
  constructor
  · rintro ⟨h,i⟩
    exact ⟨function_iff.mp h,fun x z y _ _ h' =>
      i x z y (member.mpr h'.1) (member.mpr h'.2)⟩
  · rintro ⟨h,i⟩
    have hf := function_iff.mpr h
    exact ⟨hf,fun x z y hx hz => i x z y ((hf.2.1 x).mpr ⟨y,hx⟩)
      ((hf.2.1 z).mpr ⟨y,hz⟩) ⟨member.mp hx,member.mp hz⟩⟩

theorem less_iff : (S M).CardinalLessOrEqual I a b ↔ Ic.card a ≤ Ic.card b := by
  rw [Ic.card_le,← Reading.le]
  exact exists_congr fun _ => injection_iff

theorem equi_iff : (S M).Equinumerous I a b ↔ Size E a b := by
  refine exists_congr fun _ => and_congr injection_iff ?_
  exact forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr Iff.rfl member

theorem equi_card (h : (S M).Equinumerous I a b) : Ic.card a = Ic.card b := by
  obtain ⟨g,i,t⟩ := Reading.size.mp (equi_iff.mp h)
  exact le_antisymm (Ic.card_le.mpr ⟨_,g.df,i⟩) (Ic.card_le.mpr (Emb.of_surj g.df t))

theorem ordinal : (S M).IsOrdinal a ↔ On a := by
  constructor
  · intro h
    exact ⟨h.transitive,fun y hy z hz u hu => h.wellOrder.linear.trans u
      (h.transitive _ (h.transitive _ hy _ hz) _ hu) z (h.transitive _ hy _ hz) y hy hu hz⟩
  · intro h
    refine ⟨h.1,⟨⟨fun _ _ => mem_irrefl _,fun u _ z _ y hy hu hz =>
      h.2 y hy z hz u hu,fun x hx y hy => ?_⟩,fun B hb ht => ?_⟩⟩
    · rcases On.tri y (h.mem hx) (h.mem hy) with l|e|g
      · exact .inr (.inl l)
      · exact .inl ((same _ _).mpr e)
      · exact .inr (.inr g)
    · obtain ⟨z,hz,d⟩ := foundation' (x := (B : M)) ht
      refine ⟨z,hz,fun y hy => ?_⟩
      rcases On.tri y (h.mem (hb z hz)) (h.mem (hb y hy)) with l|e|g
      · exact .inr l
      · exact .inl ((same _ _).mpr e)
      · exact (d y g hy).elim

theorem omega_read (M : Type) [SetModel M] : (S M).IsOmega (omega M) := by
  constructor
  · exact ⟨⟨emp,not_mem_emp,isInd_omega.1⟩,fun x hx =>
      ⟨suc x,fun z => mem_suc.trans (or_congr Iff.rfl (same z x).symm),isInd_omega.2 _ hx⟩⟩
  · rintro A ⟨⟨e,he,h⟩,s⟩ z hz
    have ee : e = (emp : M) := set_ext fun x => iff_of_false (he x) (not_mem_emp _)
    refine mem_omega.mp hz A ⟨ee ▸ h,fun x hx => ?_⟩
    obtain ⟨y,hy,hy'⟩ := s x hx
    have ey : y = suc x := set_ext fun u =>
      (hy u).trans ((or_congr Iff.rfl (same u x)).trans mem_suc.symm)
    exact ey ▸ hy'

theorem infinite_read (k : Ic M) (hinf : Ic.omega M ≤ k) :
    (S M).IsInfiniteCardinal I (omega M) k.set := by
  refine ⟨⟨ordinal.mpr k.on,fun a ha h => ?_⟩,less_iff.mpr ?_⟩
  · exact ne_of_lt ((Ic.mem_iff (k.on.mem ha) k).mp ha)
      ((equi_card h).trans (Ic.card_set k))
  · rw [Ic.card_set]; exact hinf

theorem hartogs_read (k : Ic M) : (S M).IsHartogsNumber I k.succ.set k.set := by
  refine ⟨ordinal.mpr k.succ.on,fun a ha => ?_⟩
  exact (Ic.hartogs (ordinal.mp ha) k).trans (Ic.card_le.symm.trans less_iff.symm)

end
end Puente.Enlace
