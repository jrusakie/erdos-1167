import Certificado.Flechas

/-!
The internal stepping-up principle, with cardinals, is sufficient for
the original closed sentence. Targets need not be initial ordinals on
input. Both the domain and the type of colours may be arbitrary sets.
-/
namespace Puente.Partition
open StdTypes Set Dlt
noncomputable section

variable {M A Γ : Type} [SetModel M] [StableOmega M] [Cod M A] [Small M A] [Cod M Γ]
  {R : M → M → Prop} {k : Γ → Ic M} {r : ℕ}

theorem negative_iff (t : Γ → M) (e : ∀ i b, R (t i) b ↔ k i ≤ Ic.card b) :
    ¬ Reading.Part M (X := A) R r t ↔ Fails (Ic.mk M A) r k := by
  constructor
  · intro hn
    unfold Reading.Part at hn
    push Not at hn
    obtain ⟨f,df,hf⟩ := hn
    have bad : Bad k r f :=
      ⟨df,fun i X dx hx hs => hf i _ dx ((e _ _).mpr hx) fun s h l => hs s l (fun a ha => h a ha)⟩
    exact bad.fails le_rfl
  · intro h p
    obtain ⟨f,df,hf⟩ := h.on_type (le_refl (Ic.mk M A))
    obtain ⟨i,X,dx,hx,hs⟩ := p _ df
    exact hf i X dx ((e _ _).mp hx) (fun s l g => hs s (fun _ ha => g ha) l)

def Next {M Γ : Type} [SetModel M] (k : Γ → Ic M) : Γ → Ic M := fun i => (k i).plus

def Step (M : Type) [SetModel M] [StableOmega M] (r : ℕ) :=
  ∀ (l : Ic M), Ic.omega M ≤ l → ∀ (Γ : Type) [Cod M Γ] [Small M Γ] [Nontrivial Γ],
    ∀ (k : Γ → Ic M), Df M k → (∀ i, Ic.nat M (r+1) ≤ k i) →
    Fails l r k → Fails l.exp (r+1) (Next k)

omit [StableOmega M] [Cod M Γ] in
theorem low_next (h : ∀ i, Ic.nat M (r+1) ≤ k i) (i : Γ) :
    Ic.nat M (r+2) ≤ Next k i := by
  rw [← Ic.plus_nat]
  exact Ic.plus_mono (h i)

theorem of_step (p : ∀ r, 2 ≤ r → Step M r) : Reading.NSU M := by
  intro r hr L hL I hI T hT good
  let k (i : El I) := Ic.card (T i)
  by_contra hn
  have neg := (negative_iff (k := k) T (fun _ _ => Reading.le.trans Ic.card_le.symm)).mp hn
  rw [Ic.mk_el] at neg
  have h : ∀ i, Ic.nat M (r+1) ≤ k i := by
    intro i
    unfold k
    rw [← Ic.mk_el]
    exact Ic.mk_le.mpr (hT i)
  have neg' := p r hr (Ic.card L) (Ic.card_le.mpr hL) _ k (by unfold k; fun_prop) h neg
  apply (negative_iff (A := El (pow L)) (k := Next k) T (fun _ _ => Ic.le1)).mpr _ good
  rwa [Ic.mk_el,← Ic.exp_eq]

end
end Puente.Partition
