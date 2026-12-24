import Certificado.Fragmento

/-!
Definability of the forcing relation with parameters. This is the step
that licenses the uses of Gen.meet and Gen.below in the truth lemma.
-/
namespace Puente.Fragment.Form
open Tables
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
  {A : Obj M} {n : ℕ} {Γ : Fin n → Arrow M}

theorem raw_df (φ : Form M A Γ) : ∀ {U : Type} [Cod M U] {g : U → A.ty}
    {v : U → Fin n → M} {f : U → P},
    Df M g → (∀ i, Df M (fun z => v z i)) → Df M f →
      Df M (fun z => raw φ (g z) (v z) (f z)) := by
  induction φ with
  | app i x s dx ds =>
    intro U _ g v f hg hv hf
    exact df_entry hf (hv i) (dx.comp hg) (ds.comp hg)
  | chk t dt =>
    intro U _ g v f hg _ _
    exact dt.comp hg
  | and φ ψ ih ik =>
    intro U _ g v f hg hv hf
    exact (ih hg hv hf).and (ik hg hv hf)
  | or φ ψ ih ik =>
    intro U _ g v f hg hv hf
    have H := ih (g := fun z : (U × P) × P => g z.1.1) (v := fun z => v z.1.1)
      (f := fun z => z.2) (by fun_prop) (fun i => (hv i).comp (by fun_prop)) (by fun_prop)
    have K := ik (g := fun z : (U × P) × P => g z.1.1) (v := fun z => v z.1.1)
      (f := fun z => z.2) (by fun_prop) (fun i => (hv i).comp (by fun_prop)) (by fun_prop)
    simp only [raw]
    fun_prop
  | imp φ ψ ih ik =>
    intro U _ g v f hg hv hf
    have H := ih (g := fun z : U × P => g z.1) (v := fun z => v z.1)
      (f := fun z => z.2) (by fun_prop) (fun i => (hv i).comp (by fun_prop)) (by fun_prop)
    have K := ik (g := fun z : U × P => g z.1) (v := fun z => v z.1)
      (f := fun z => z.2) (by fun_prop) (fun i => (hv i).comp (by fun_prop)) (by fun_prop)
    simp only [raw]
    fun_prop
  | all X φ ih =>
    intro U _ g v f hg hv hf
    exact Df.all (p := fun z x => raw φ (g z,x) (v z) (f z))
      (ih (g := fun z : U × X.ty => (g z.1,z.2)) (v := fun z => v z.1)
        (f := fun z => f z.1) (by fun_prop) (fun i => (hv i).comp (by fun_prop)) (by fun_prop))
  | ex X φ ih =>
    intro U _ g v f hg hv hf
    have H := ih (g := fun z : ((U × P) × P) × X.ty => (g z.1.1.1,z.2))
      (v := fun z => v z.1.1.1) (f := fun z => z.1.2) (by fun_prop)
      (fun i => (hv i).comp (by fun_prop)) (by fun_prop)
    simp only [raw]
    fun_prop
  | allF B φ ih =>
    intro U _ g v f hg hv hf
    have H := ih (g := fun z : (U × P) × M => g z.1.1)
      (v := fun z => Fin.cons z.2 (v z.1.1)) (f := fun z => z.1.2)
      (by fun_prop) (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Df.snd'
        · exact (hv j).comp (f := fun z : (U × P) × M => z.1.1) (by fun_prop))
      (by fun_prop)
    simp only [raw]
    fun_prop
  | exF B φ ih =>
    intro U _ g v f hg hv hf
    have H := ih (g := fun z : ((U × P) × P) × M => g z.1.1.1)
      (v := fun z => Fin.cons z.2 (v z.1.1.1)) (f := fun z => z.1.2)
      (by fun_prop) (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Df.snd'
        · exact (hv j).comp (f := fun z : ((U × P) × P) × M => z.1.1.1) (by fun_prop))
      (by fun_prop)
    simp only [raw]
    fun_prop

theorem raw_pred (φ : Form M A Γ) (a : A.ty) (v : Fin n → M) : Df M (raw (P := P) φ a v) :=
  φ.raw_df (g := fun _ => a) (v := fun _ => v) (f := id) (Df.const _) (fun _ => Df.const _) Df.id

end Puente.Fragment.Form
