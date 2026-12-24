import Certificado.MedidaInterfaz
import Certificado.Medidas

/-!
Measures on the subtype and on the whole power set. No bijection of
these two domains is presumed. We restrict along the inclusion in one
direction and push forward along it in the other.
-/
open Set Filter Cardinal OAI.PartitionConsistency OAI.PartitionConsistency.Formula
namespace Erdos1167.Certificate.Measure
universe u

theorem kappa_iff {κ : Cardinal.{u}} {A : Type u} {F : Filter A} :
    IsKappaComplete κ F ↔ CardinalInterFilter F κ := by
  constructor
  · intro h
    refine ⟨fun S hS hF => ?_⟩
    have H := h hS (fun i : S => i.1) (fun i => hF _ i.2)
    exact mem_of_superset H fun x hx s hs => mem_iInter.mp hx ⟨s,hs⟩
  · intro h ι hi f hf
    exact (cardinal_iInter_mem hi).mpr hf

theorem kappa_map {κ : Cardinal.{u}} {A B : Type u} {U : Ultrafilter A}
    (h : IsKappaComplete κ (U : Filter A)) (f : A → B) :
    IsKappaComplete κ (U.map f : Filter B) := by
  intro ι hi S hS
  have H := h hi (fun i => f ⁻¹' S i) hS
  change (f ⁻¹' (⋂ i, S i)) ∈ (U : Filter A)
  exact mem_of_superset H fun x hx => mem_iInter.mpr fun i => mem_iInter.mp hx i

theorem kappa_comap {κ : Cardinal.{u}} {A B : Type u} {U : Ultrafilter B}
    (h : IsKappaComplete κ (U : Filter B)) {f : A → B}
    (hf : Function.Injective f) (hr : range f ∈ U) :
    IsKappaComplete κ (U.comap hf hr : Filter A) := by
  intro ι hi S hS
  have H := h hi (fun i => f '' S i) (fun i => (U.mem_comap hf hr).mp (hS i))
  refine (U.mem_comap hf hr).mpr (mem_of_superset (inter_mem hr H) ?_)
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  refine ⟨x,mem_iInter.mpr fun i => ?_,rfl⟩
  obtain ⟨y,hy,he⟩ := mem_iInter.mp hx i
  exact hf he ▸ hy

theorem supports {L : Type u} {lam : Cardinal.{u}} :
    Textbook.NormalFine L lam.ord.ToType ↔
      ∃ U : Ultrafilter (SmallSubsets #L lam), U.IsFineNormalOnSmallSubsets := by
  let A := lam.ord.ToType
  let i : SmallSubsets #L lam → Set A := Subtype.val
  have hi : Function.Injective i := Subtype.val_injective
  constructor
  · rintro ⟨D,hc,hs,hf,hn⟩
    have hr : range i ∈ D := hs.mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
    refine ⟨D.comap hi hr,kappa_comap (kappa_iff.mpr hc) hi hr,fun a => ?_,fun B hB => ?_⟩
    · refine (D.mem_comap hi hr).mpr ?_
      exact (hs.and (hf a)).mono fun x hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    · refine (D.mem_comap hi hr).mpr ?_
      have H := hn (fun a => i '' B a) (fun a => (D.mem_comap hi hr).mp (hB a))
      refine (hs.and H).mono fun x hx => ⟨⟨x,hx.1⟩,fun a ha => ?_,rfl⟩
      obtain ⟨y,hy,he⟩ := hx.2 a ha
      exact hi (show i y = i ⟨x,hx.1⟩ from he) ▸ hy
  · rintro ⟨U,hc,hf,hn⟩
    refine ⟨U.map i,kappa_iff.mp (kappa_map hc i),?_,fun a => hf a,fun B hB => ?_⟩
    · exact (show ∀ᶠ x in (U : Filter _), #(i x) < #L from .of_forall fun x => x.2)
    · exact hn (fun a => i ⁻¹' B a) hB

theorem local_iff {L : Type u} {ρ : Cardinal.{u}} (hL : ℵ₀ < #L) (hρ : #L ≤ ρ) :
    SupercompactUpTo ρ L ↔ Cardinal.IsLambdaSupercompact #L ρ := by
  have eq : #ρ.ord.ToType = ρ := by simp
  exact ⟨fun h => ⟨hL,hρ,supports.mp (h _ eq.le)⟩,
    fun h => Textbook.supercompactUpTo_of_one eq.ge (supports.mpr h.2.2)⟩

theorem global_iff {L : Type u} :
    (ℵ₀ < #L ∧ ∀ X : Type u, Textbook.NormalFine L X) ↔ Cardinal.IsSupercompact #L := by
  constructor
  · rintro ⟨hL,h⟩
    exact ⟨hL,fun ρ hρ => ⟨hL,hρ,supports.mp (h _)⟩⟩
  · intro h
    exact ⟨h.1,fun X => ((local_iff h.1 (le_max_left #L #X)).mpr
      (h.2 _ (le_max_left _ _))) X (le_max_right _ _)⟩

theorem supercompact_iff :
    Realize ZFUniverse.E.{u} Fin.elim0 SC ↔ ∃ κ : Cardinal.{u}, κ.IsSupercompact := by
  rw [faithful_SC]
  constructor
  · rintro ⟨L,h⟩
    exact ⟨#L,global_iff.mp h⟩
  · rintro ⟨κ,h⟩
    exact ⟨κ.ord.ToType,global_iff.mpr (by simpa using h)⟩

/-- Only one local degree at the *same* L is needed after forcing. -/
theorem one_support_suffices {K L B : Type u} [LinearOrder K] [LinearOrder L]
    {D : Systems K L B} (h : (PhiV K L B D).Holds)
    (hsc : Cardinal.IsLambdaSupercompact #L (Order.succ (bethOmega #L))) :
    Consistent (SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {FO.Q.neg}) :=
  FO.consistent_not_Q ⟨K,L,B,_,_,D,h,(local_iff hsc.1 hsc.2.1).mpr hsc⟩

end Erdos1167.Certificate.Measure
