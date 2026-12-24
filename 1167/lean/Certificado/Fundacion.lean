import Certificado.Particion
import Certificado.Clubes

/-! Restrictions used only downstream of the well-founded witness. -/
namespace Puente
open StdTypes
noncomputable section
class Founded (M : Type) [SetModel M] : Prop where
  wf : WellFounded (SetModel.E (M := M))

variable {M α γ : Type} [SetModel M] [Cod M α] [Cod M γ]

instance Founded.stable [h : Founded M] : StableOmega M := stable_of_wf h.wf

theorem WO.wf [Founded M] [Small M α] {r : α → α → Prop} (h : WO M r) : WellFounded r := by
  obtain ⟨_,f,_,_,_,e⟩ := h.collapse
  exact Subrelation.wf (r := InvImage SetModel.E f)
    (fun {a b} l => (e b _).mpr ⟨a,l,rfl⟩) (InvImage.wf _ Founded.wf)

theorem IWO.wf (M : Type) [SetModel M] [Founded M] {X : Type}
    [Cod M X] [Small M X] [LinearOrder X] [IWO M X] : WellFoundedLT X :=
  (IWO.wo (M := M)).wf

instance Ic.wf [Founded M] (k : Ic M) : WellFoundedLT k.V := IWO.wf M

namespace StdTypes

theorem bool_prop : Function.Bijective (fun b : Bool => b = true) := by
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all
  · intro p
    by_cases h : p
    · exact ⟨true,by simp [h]⟩
    · exact ⟨false,by simp [h]⟩

scoped instance cBool : Cod M Bool := via M _ bool_prop
scoped instance sBool : Small M Bool := Small.of_mem (all M Prop) fun b => mem_all (b = true)

theorem emb_prop (M : Type) [SetModel M] : Emb M Bool Prop :=
  ⟨_,finite_map _,bool_prop.1⟩
theorem prop_emb (M : Type) [SetModel M] : Emb M Prop Bool :=
  Emb.of_surj (finite_map _) bool_prop.2

@[fun_prop] theorem df_decide {p : γ → Prop} [DecidablePred p] (d : Df M p) :
    Df M (fun x => decide (p x)) :=
  (Df.ite (M := M) (p := p) (f := fun _ => true) (g := fun _ => false)
    d (by fun_prop) (by fun_prop)).congr fun a => by by_cases h : p a <;> simp [h]

end StdTypes

namespace Dlt

abbrev Pt (M : Type) [SetModel M] (Λ : Type) [Cod M Λ] := Fn M Λ Bool
variable {Λ : Type} [Cod M Λ] [Small M Λ]

def rel (M : Type) [SetModel M] (Λ : Type) [Cod M Λ] [Small M Λ] : Pt M Λ → Pt M Λ → Prop :=
  (exists_WO (M := M) (α := Pt M Λ)).choose

theorem wo (M : Type) [SetModel M] (Λ : Type) [Cod M Λ] [Small M Λ] : WO M (rel M Λ) :=
  (exists_WO (M := M) (α := Pt M Λ)).choose_spec

scoped instance ptLin : LinearOrder (Pt M Λ) := (wo M Λ).lin
scoped instance ptIwo : IWO M (Pt M Λ) := (wo M Λ).iwo
scoped instance ptWF [Founded M] : WellFoundedLT (Pt M Λ) := (wo M Λ).wf

theorem mk_pt (M : Type) [SetModel M] (Λ : Type) [Cod M Λ] [Small M Λ] :
    Ic.mk M (Pt M Λ) = (Ic.mk M Λ).exp := by
  rw [Ic.exp_mk]
  exact le_antisymm (Ic.mk_le.mpr (emb_prop _).post) (Ic.mk_le.mpr (prop_emb _).post)

omit [Small M Λ] in
theorem diff {x y : Pt M Λ} (h : x ≠ y) : ∃ i, x i ≠ y i := by
  by_contra! h'
  exact h (Fn.ext' h')

end Dlt
end
end Puente
