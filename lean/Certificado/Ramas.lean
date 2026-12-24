import Certificado.Ramificacion
import Certificado.Tuplas

/-!
Ramification in a set model, including the two different target sizes
of Lemma 1.1. Only a definable subset of the palette is distinguished.
-/
namespace Puente.Partition
open StdTypes Dlt Set
noncomputable section
variable {M W Γ : Type} [SetModel M] [Founded M] [Cod M W] [Small M W]
   [LinearOrder W] [IWO M W] [Cod M Γ] [Small M Γ] {t v l : Ic M}

def Flat (f : W → W → Γ) (i : Γ) (X : Set W) :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → f x y = i

theorem fibres (ch : CHolds M) (hi : Ic.omega M < t) (hc : Ic.mk M Γ < t)
    (hw : t < Ic.mk M W) {f : W → W → Γ} (df : Df M (fun z : W × W => f z.1 z.2)) :
    ∃ b : t.V → Γ, Df M b ∧ ∀ i, ∃ X : Set W, Df M (fun x => x ∈ X) ∧ Flat f i X ∧
      countIn M X = num M (fun x => b x = i) := by
  obtain ⟨y,e,de,me,h⟩ := Tree.end_pairs ch hi hc hw df
  refine ⟨fun x => f (e x) y,by fun_prop,fun i => ?_⟩
  let S := {x | f (e x) y = i}
  have ds : Df M (fun x => x ∈ S) := by unfold S; fun_prop
  refine ⟨e '' S,df_image ds de,?_,count_image ds de me.injective.injOn⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,_,rfl⟩ l
  exact (h x z (me.lt_iff_lt.mp l)).trans hx

theorem erdos_rado (ch : CHolds M) (hi : Ic.omega M < t) (reg : t.Regular)
    (hc : Ic.mk M Γ < t) (hw : t < Ic.mk M W)
    {f : W → W → Γ} (df : Df M (fun z : W × W => f z.1 z.2)) :
    ∃ i X, Df M (fun x => x ∈ X) ∧ Flat f i X ∧ t ≤ countIn M X := by
  obtain ⟨b,db,hb⟩ := fibres ch hi hc hw df
  obtain ⟨i,hi⟩ := fibre reg (p := fun _ => True) (by fun_prop) db hc
    (num_all.trans (Ic.mk_V t)).ge
  obtain ⟨X,dx,hx,e⟩ := hb i
  exact ⟨i,X,dx,hx,e.symm ▸ (by simpa using hi : t ≤ num M (fun x => b x = i))⟩

theorem ramification (ch : CHolds M) (hv : Ic.omega M ≤ v) (ht : v < t)
    (hc : Ic.mk M Γ ≤ v) (hw : t < Ic.mk M W)
    {p : Γ → Prop} (dp : Df M p) (hp : num M p < t.cf)
    {f : W → W → Γ} (df : Df M (fun z : W × W => f z.1 z.2)) :
    ∃ i X, Df M (fun x => x ∈ X) ∧ Flat f i X ∧
      ((p i ∧ t ≤ countIn M X) ∨ (¬p i ∧ v < countIn M X)) := by
  have hi := hv.trans_lt ht
  obtain ⟨b,db,hb⟩ := fibres ch hi (hc.trans_lt ht) hw df
  suffices ∃ i, (p i ∧ t ≤ num M (fun x => b x = i)) ∨
      (¬p i ∧ v < num M (fun x => b x = i)) by
    obtain ⟨i,h⟩ := this
    obtain ⟨X,dx,hx,e⟩ := hb i
    exact ⟨i,X,dx,hx,by rw [e]; exact h⟩
  by_contra! h
  have small := num_cover_lt hi dp (q := fun x => p (b x)) (R := fun i x => b x = i)
    (by fun_prop) (by fun_prop) hp (fun i pi => (h i).1 pi) (fun x hx => ⟨b x,hx,rfl⟩)
  have rest := num_cover hv (p := fun i => ¬ p i) (q := fun x => ¬ p (b x))
    (R := fun i x => b x = i) (by fun_prop) (by fun_prop) (by fun_prop)
    ((num_le (by fun_prop)).trans hc) (fun i pi => (h i).2 pi) (fun x hx => ⟨b x,hx,rfl⟩)
  have all := num_or_lt hi.le (by fun_prop) (by fun_prop) small (rest.trans_lt ht)
  exact (not_le.mpr all) ((num_all.trans (Ic.mk_V t)).ge.trans
    (num_mono (by fun_prop) (by fun_prop) (fun x _ => Classical.em (p (b x)))))

theorem many_targets (ch : CHolds M) (hv : Ic.omega M ≤ v) (ht : v < t)
    (hc : Ic.mk M Γ ≤ v) (hl : t < l) {k : Γ → Ic M} (dk : Df M k)
    (top : ∀ i, k i ≤ t) (bad : Fails l 2 k) :
    t.cf ≤ num M (fun i => v < k i) := by
  obtain ⟨f,df,hf⟩ := bad
  by_contra! small
  obtain ⟨i,X,dx,hx,h⟩ := ramification ch hv ht hc (hl.trans_eq (Ic.mk_V l).symm)
    (by fun_prop) small (f := fun x y => f {x,y}) (by fun_prop)
  refine hf i X dx ?_ (hom2_iff.mpr hx)
  rcases h with ⟨_,h⟩|⟨h,s⟩
  · exact (top i).trans h
  · exact (le_of_not_gt h).trans s.le

theorem no_bound (ch : CHolds M) (hv : Ic.omega M ≤ v)
    (hc : Ic.mk M Γ ≤ v) (hl : v.succ < l) {k : Γ → Ic M}
    (top : ∀ i, k i ≤ v.succ) (bad : Fails l 2 k) : False := by
  obtain ⟨f,df,hf⟩ := bad
  obtain ⟨i,X,dx,hx,h⟩ := erdos_rado ch (hv.trans_lt v.lt_succ) (Ic.regular_succ hv)
    (hc.trans_lt v.lt_succ) (hl.trans_eq (Ic.mk_V l).symm) (f := fun x y => f {x,y}) (by fun_prop)
  exact hf i X dx ((top i).trans h) (hom2_iff.mpr hx)

end
end Puente.Partition
