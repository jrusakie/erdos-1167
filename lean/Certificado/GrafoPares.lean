import Certificado.Ordenar
import Certificado.ParesMag

/-! The negative pair relation, as a counterexample to the literal
bounded graph predicate of the first-order sentence. -/
namespace Puente.Reading
open StdTypes Erdos1167.FO.Controls
open scoped Classical
noncomputable section

variable {M L : Type} [SetModel M] [Cod M L] [Small M L] [LinearOrder L] [IWO M L]
local notation "E" => (SetModel.E (M := M))

def targets (d : M) : Fn M (Om M) M :=
  ⟨fun i => if i = Om.zero then d else (numeral M 3).val,by fun_prop⟩

theorem targets_zero (d : M) : targets d Om.zero = d := ite_eq_left rfl

theorem targets_other {i : Om M} (h : i ≠ Om.zero) (d : M) :
    targets d i = (numeral M 3).val := ite_eq_right h

theorem ordered_pairs {f : L → L → Om M} (df : Df M (fun t : L × L => f t.1 t.2)) :
    ∃ F, Colouring E F (all M L) (numeral M 2).val (omega M) ∧
      ∀ x y, x < y → ∀ i, Edge E F (members M {x,y}) i ↔ i = (f x y).val := by
  let g (t : L × L) := pr (members M {t.1,t.2})
    (if t.1 < t.2 then (f t.1 t.2).val else (f t.2 t.1).val)
  have dg : Df M g := by
    have d : Df M (fun t : L × L => members M {t.1,t.2}) := by
      unfold members
      apply Df.compr
      simp only [Finset.mem_insert,Finset.mem_singleton]
      fun_prop
    unfold g
    fun_prop
  have he (x y : L) (h : x < y) (i : M) :
      Edge E (img g) (members M {x,y}) i ↔ i = (f x y).val := by
    rw [edge,mem_img dg]
    constructor
    · rintro ⟨⟨a,b⟩,hp⟩
      obtain ⟨hs,hi⟩ := pr_inj.mp hp
      have hh : ({x,y} : Finset L) = {a,b} := members_injective.mp hs
      have hx : x ∈ ({a,b} : Finset L) := hh ▸ (show x ∈ ({x,y} : Finset L) by simp)
      have hy : y ∈ ({a,b} : Finset L) := hh ▸ (show y ∈ ({x,y} : Finset L) by simp)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with eq|eq
      · exact (h.ne eq.symm).elim
      · subst b
        exact hi.trans (ite_eq_left h)
      · subst a
        exact hi.trans (ite_eq_right h.not_gt)
      · exact (h.ne eq.symm).elim
    · rintro rfl
      exact ⟨(x,y),pr_inj.mpr ⟨rfl,(ite_eq_left h).symm⟩⟩
  refine ⟨img g,?_,he⟩
  rintro s ⟨hs,cs⟩
  obtain ⟨x,y,h,rfl⟩ := pair_list hs cs
  exact ⟨_,(f x y).property,he x y h⟩

theorem reject_pairs (h : NoPairs M L (Om.zero (M := M))) :
    ¬ Erdos1167.FO.Controls.Arrow E (Erdos1167.FO.Controls.Le E)
      (all M L) (numeral M 2).val (omega M) (cd (targets (all M L))) := by
  obtain ⟨f,df,tri,hit⟩ := h
  obtain ⟨F,hF,rule⟩ := ordered_pairs df
  intro arr
  obtain ⟨j,hj,b,hb,Y,sY,lb,mono⟩ := arr F hF
  let i : Om M := ⟨j,hj⟩
  have eq : b = targets (all M L) i := (at_el _ hj).mp hb
  rw [eq] at lb
  let p (x : L) := (cd x : M) ε Y
  have dp : Df M p := by unfold p; fun_prop
  have cover (a) (ha : a ε Y) : ∃ x : L, p x ∧ cd x = a := by
    obtain ⟨x,hx⟩ := in_all (sY a ha)
    exact ⟨x,by unfold p; rwa [hx],hx⟩
  have H (x y) (hx : p x) (hy : p y) (lt : x < y) : f x y = i := by
    refine Subtype.ext ((rule x y lt j).mp (mono _ ⟨?_,?_⟩)).symm
    · intro a ha
      obtain ⟨t,rfl,ht⟩ := (mem_members _ _).mp ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact hx
      · exact hy
    · exact (size_members _ 2).mpr (by simp [lt.ne])
  by_cases zi : i = Om.zero
  · rw [zi,targets_zero] at lb
    have hY : compr p = Y := by
      refine set_ext fun a => ?_
      rw [mem_compr dp]
      constructor
      · rintro ⟨x,rfl,hx⟩
        exact hx
      · intro ha
        obtain ⟨x,hx,e⟩ := cover a ha
        exact ⟨x,e.symm,hx⟩
    have large : Ic.mk M L ≤ num M p := by
      unfold num
      rw [hY]
      exact Ic.card_le.mpr (le.mp lb)
    obtain ⟨x,y,hx,hy,lt,hne⟩ := hit p dp large
    exact hne ((H x y hx hy lt).trans zi)
  · rw [targets_other zi] at lb
    obtain ⟨e,_,ie⟩ := (finite_le 3).mp lb
    obtain ⟨t,m,hp,_⟩ := increasing (f := cd) cover e ie
    have a := m (show (0 : Fin 3) < 1 by decide)
    have b' := m (show (1 : Fin 3) < 2 by decide)
    exact tri _ zi _ _ _ a b' (H _ _ (hp 0) (hp 1) a)
      (H _ _ (hp 0) (hp 2) (a.trans b')) (H _ _ (hp 1) (hp 2) b')

end
end Puente.Reading
