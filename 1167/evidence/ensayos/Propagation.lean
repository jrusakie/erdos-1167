import Propagation.Measures

/- Diagnostic conversion between collection and indexed completeness. -/
set_option autoImplicit false
set_option pp.universes true
universe u
open Propagation Cardinal Filter
namespace Compare436
#check @Propagation.Supercompact.strongCompact
#print axioms Propagation.Supercompact.strongCompact
#check @Propagation.StrongCompact.measurable
#print axioms Propagation.StrongCompact.measurable
#check @Propagation.all_ae
#print axioms Propagation.all_ae
#check @Propagation.StrongCompact.obtainFilter
#print axioms Propagation.StrongCompact.obtainFilter

def Indexed {I : Type u} (κ : Cardinal.{u}) (U : Ultrafilter I) : Prop :=
  ∀ (X : Type u), #X < κ → ∀ p : X → I → Prop,
    (∀ x, ∀ᶠ i in (U : Filter I), p x i) → ∀ᶠ i in (U : Filter I), ∀ x, p x i

theorem indexed_iff {I : Type u} {κ : Cardinal.{u}} {U : Ultrafilter I} :
    Indexed κ U ↔ CompleteAt κ U := by
  constructor
  · intro h S hs hu
    have H := h S hs (fun s i => i ∈ s.val) (fun s => hu s.val s.property)
    exact H.mono fun i hi s hn => hi ⟨s, hn⟩
  · intro h X hx p hp
    exact all_ae h hx hp

theorem consequence {κ : Cardinal.{u}} (hs : Supercompact κ) :
    StrongCompact κ ∧ MeasurableAt κ ∧
    ∀ lam : Cardinal.{u}, κ ≤ lam →
      ∃ U : Ultrafilter (Small κ lam.ord.ToType),
        Fine U (fun s => s.val) ∧ Indexed κ U ∧ Diagonal U := by
  refine ⟨hs.strongCompact, hs.strongCompact.measurable, fun lam hl => ?_⟩
  obtain ⟨U, hU, hc, hn⟩ := hs.2 lam.ord.ToType (by simpa using hl)
  exact ⟨U, hU, indexed_iff.mpr hc, hn⟩

#check @indexed_iff
#print axioms indexed_iff
#check @consequence
#print axioms consequence

end Compare436
