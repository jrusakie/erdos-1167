import Certificado.Canonica

/-!
Ramification for two and three arguments. Short paths ending at their
target are injected into tables of labels on a proper initial square.
The tables need not be all the external functions on that square.
-/
namespace Puente.Tree
open StdTypes Set
noncomputable section
variable {M W Γ : Type} [SetModel M] [Founded M] [Cod M W] [Small M W]
  [LinearOrder W] [IWO M W] [Cod M Γ] [Small M Γ] {k : Ic M}

omit [IWO M W] in
theorem first_small (ch : CHolds M) (hi : Ic.omega M < k) (hc : Ic.mk M Γ < k)
    (f : Labels M W Γ) {g : W → Fn M k.V W} (dg : Df M g) (h : ∀ y, Canon f y (g y))
    (t : k.V) : num M (fun y => First (g y) y t) ≤ k := by
  let I := {x : k.V // x < t}
  have sm : Ic.mk M I < k := by
    have e := Ic.V_lt t
    rw [num_sub] at e
    exact e
  have sm2 : Ic.mk M (I × I) < k :=
    (Ic.pair_le (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)).trans_lt (max_lt hi sm)
  let c (y : W) : Fn M (I × I) Γ :=
    ⟨fun z => f (g y z.1.val,g y z.2.val,y),by unfold I; fun_prop⟩
  have dc : Df M c := by unfold c I; apply Df.lam; fun_prop
  refine le_trans (bound_num (by simp only [First,ne_eq]; fun_prop) dc ?_) (Ic.ch_bound ch hi sm2 hc)
  intro x hx y hy e
  have same (i j : k.V) (l : i < t) (r : j < t) :
      f (g x i,g x j,x) = f (g y i,g y j,y) :=
    congrFun (congrArg Fn.toFun e) (⟨i,l⟩,⟨j,r⟩)
  have both := compare (h x) (h y) hx hy same t le_rfl
  exact hx.1.symm.trans ((le_antisymm both.1 both.2).trans hy.1)

theorem long_path (ch : CHolds M) (hi : Ic.omega M < k) (hc : Ic.mk M Γ < k)
    (hw : k < Ic.mk M W) (f : Labels M W Γ) :
    ∃ (y : W) (e : k.V → W), Df M e ∧ StrictMono e ∧
      ∀ i j t, i < t → j < t → f (e i,e j,e t) = f (e i,e j,y) := by
  obtain ⟨g,dg,hg⟩ := forest f k.V
  by_cases h : ∃ y, ∀ i, g y i ≠ y
  · obtain ⟨y,h⟩ := h
    exact ⟨y,_,(g y).df,(hg y).long h⟩
  push Not at h
  have every (y : W) : ∃ t, First (g y) y t := by
    obtain ⟨t,ht,least⟩ := IWO.min (M := M) (p := fun i => g y i = y) (by fun_prop) (h y)
    exact ⟨t,ht,fun i l e => not_lt_of_ge (least _ e) l⟩
  have small := num_cover hi.le (p := fun _ : k.V => True) (q := fun _ : W => True)
    (R := fun t y => First (g y) y t) (by fun_prop) (by fun_prop)
    (by simp only [First,ne_eq]; fun_prop) (num_all.trans (Ic.mk_V k)).le
    (fun t _ => first_small ch hi hc f dg hg t) (fun y _ => (every y).imp fun _ h => ⟨trivial,h⟩)
  exact (not_le.mpr hw (num_all.symm.trans_le small)).elim

theorem end_pairs (ch : CHolds M) (hi : Ic.omega M < k) (hc : Ic.mk M Γ < k)
    (hw : k < Ic.mk M W) {f : W → W → Γ} (df : Df M (fun z : W × W => f z.1 z.2)) :
    ∃ (y : W) (e : k.V → W), Df M e ∧ StrictMono e ∧ ∀ i j, i < j → f (e i) (e j) = f (e i) y := by
  let F : Labels M W Γ := ⟨fun z => f z.1 z.2.2,by fun_prop⟩
  obtain ⟨y,e,de,me,h⟩ := long_path ch hi hc hw F
  exact ⟨y,e,de,me,fun i j l => h i i j l l⟩

end
end Puente.Tree
