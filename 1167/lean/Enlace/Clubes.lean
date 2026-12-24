import Enlace.Continuo
import Certificado.Clubes

/-!
Transport of the actual internal club system. Each proper cut embeds
below the label of a later club point. Thus a bound by k on order type
suffices, even at singular k. All rows are given by one definable graph.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Thinning
open OAI.PartitionConsistency.Formula
noncomputable section

variable {M : Type} [SetModel M] {k θ : Ic M} {B F a b : M}
local notation "E" => (SetModel.E (M := M))

theorem entry : @Rd_entry_d (S M) a b F ↔ pr a b ε F :=
  member.trans Reading.edge

def clubs (F : M) (x y : θ.V) : Prop := ∃ B, pr x.val.val B ε F ∧ y.val.val ε B

theorem row {A P : M} (h : @Fn0_d (S M) A P F) {t : θ.V}
    (ht : @Rd_entry_d (S M) t.val.val B F) :
    clubs F t = fun y => y.val.val ε B := by
  ext y
  constructor
  · rintro ⟨C,hC,e⟩
    have hc := entry.mpr hC
    have he := h.2.2 _ (h.bound_l ht).1 _ (h.bound_l hc).2 _ (h.bound_l ht).2 hc ht
    exact he ▸ e
  · exact fun h => ⟨_,entry.mp ht,h⟩

theorem limit_mem {t : θ.V} (ht : Walk.Limit t) :
    @System.Acc (S M) θ.set θ.set t.val.val := by
  obtain ⟨x,hx⟩ := ht.1
  refine ⟨t.2,⟨x.val.val,hx⟩,fun a ha => ?_⟩
  obtain ⟨u,rfl,hu⟩ := Ic.V_proj t ha
  obtain ⟨y,_,l,r⟩ := ht.2 u hu
  exact ⟨y.val.val,r,y.2,l⟩

theorem acc_mem {t u : θ.V} (l : u < t)
    (hu : Walk.Acc (fun y : θ.V => y.val.val ε B) u) :
    @System.Acc (S M) B t.val.val u.val.val := by
  obtain ⟨x,hx⟩ := hu.1
  refine ⟨l,⟨x.val.val,hx⟩,fun a ha => ?_⟩
  obtain ⟨z,rfl,hz⟩ := Ic.V_proj u ha
  obtain ⟨y,e,ly,r⟩ := hu.2 _ hz
  exact ⟨y.val.val,r,e,ly⟩

theorem short_cut (s : @Short (S M) k.set B) {x y : θ.V} (l : x < y) (hy : y.val.val ε B) :
    num M (fun z : θ.V => z.val.val ε B ∧ z < x) < k := by
  obtain ⟨f,hf,inc⟩ := s
  obtain ⟨i,hi,fi⟩ := hf.2.1 _ hy
  let W (z : θ.V) := z.val.val ε B ∧ z < x
  have : Fact (Df M W) := ⟨by unfold W; fun_prop⟩
  have sel : ∀ z : {z // W z}, ∃ j : El (i : M), pr z.val.val.val j.val ε f := by
    intro z
    obtain ⟨j,_,fj⟩ := hf.2.1 _ z.property.1
    exact ⟨⟨j,inc _ _ _ _ (z.property.2.trans l) fj fi⟩,entry.mp fj⟩
  obtain ⟨g,dg,hg⟩ := choice (M := M)
    (R := fun (z : {z // W z}) (j : El (i : M)) => pr z.val.val.val j.val ε f) (by fun_prop) sel
  change num M W < k
  rw [num_sub]
  apply lt_of_le_of_lt _ ((Ic.mem_iff (k.on.mem hi) k).mp hi)
  rw [← Ic.mk_el]
  have lt : ∀ z w, z < w → (g z).val ε (g w).val :=
    fun z w h => inc _ _ _ _ h (entry.mpr (hg z)) (entry.mpr (hg w))
  refine Ic.mk_le.mpr ⟨g,dg,fun z w e => ?_⟩
  rcases lt_trichotomy z w with a|a|a
  · have t := lt _ _ a
    rw [e] at t
    exact (mem_irrefl _ t).elim
  · exact a
  · have t := lt _ _ a
    rw [e] at t
    exact (mem_irrefl _ t).elim

theorem clubs_at_limits (s : @Square.Holds (S M) k.set θ.set) :
    ∃ C : θ.V → θ.V → Prop, Walk.AtLimits k C := by
  obtain ⟨A,lim,F,P,_,fn,rows⟩ := s
  have atLimit : ∀ t : θ.V, Walk.Limit t → ∃ B : M, @Rd_entry_d (S M) t.val.val B F := by
    intro t ht
    obtain ⟨B,_,e⟩ := fn.2.1 _ ((lim _).mpr (limit_mem ht))
    exact ⟨B,e⟩
  refine ⟨clubs F,?_,fun t ht => ?_,fun t ht x hx => ?_,fun t ht x hx => ?_,
    fun t ht u l h => ?_,fun t ht u l h => ?_⟩
  · unfold clubs
    fun_prop
  · obtain ⟨B,e⟩ := atLimit t ht
    rw [row fn e]
    exact fun y hy => (rows _ _ e).1.1 _ hy
  · obtain ⟨B,e⟩ := atLimit t ht
    obtain ⟨y,hy,hy',g⟩ := (rows _ _ e).1.2.1 _ hx
    obtain ⟨w,rfl,_⟩ := Ic.V_proj t hy
    rw [row fn e]
    exact ⟨w,hy',g⟩
  · obtain ⟨B,e⟩ := atLimit t ht
    obtain ⟨y,hy,hy',g⟩ := (rows _ _ e).1.2.1 _ hx
    obtain ⟨w,rfl,_⟩ := Ic.V_proj t hy
    rw [row fn e]
    exact short_cut (rows _ _ e).2.1 (y := w) g hy'
  · obtain ⟨B,e⟩ := atLimit t ht
    rw [row fn e] at h ⊢
    have hu := acc_mem l h
    exact (rows _ _ e).1.2.2 _ l hu.2.1 hu.2.2
  · obtain ⟨B,e⟩ := atLimit t ht
    obtain ⟨C,c⟩ := atLimit u h.limit
    rw [row fn e] at h ⊢
    rw [row fn c]
    exact fun _ => (rows _ _ e).2.2 _ (acc_mem l h) |>.2 _ c _

theorem walks (h : Realize E Fin.elim0 BoxAll) (k : Ic M) (hi : Ic.omega M ≤ k) :
    Walk.Square k := by
  obtain ⟨C,hC⟩ := clubs_at_limits (square h k hi)
  exact ⟨_,hC.rows hi⟩

end
end Puente.Enlace
