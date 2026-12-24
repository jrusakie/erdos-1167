import Certificado.Rado

/-! A first occurrence is distinguished by its complete type on the
strict predecessors. These predecessors can be large in the model. -/
namespace Puente.ER
open StdTypes Tuples
noncomputable section
variable {M T W C : Type} [SetModel M]
  [Cod M T] [Small M T] [LinearOrder T] [IWO M T]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  [Cod M C] [Small M C] {n : ℕ}

def First (p : Fn M T W) (x : W) (t : T) := p t = x ∧ ∀ i, i < t → p i ≠ x

variable {f : Dye M W C (n+1)} {p q : Fn M T W} {t : T} {x y : W} {v : Ic M}

omit [Small M C] in
theorem compare (a : path f x p) (b : path f y q) (e : First p x t) (u : First q y t)
    (j : ∀ s, prior s t → paint f p x s = paint f q y s) : x = y := by
  have g : ∀ i, i ≤ t → p i = q i := by
    refine (IWO.wo (M := M) (α := T)).ind (p := fun i => i ≤ t → p i = q i)
      (by fun_prop) ?_
    intro i ih l
    have eq (z) (w : z < i) : p z = q z := ih z w (w.le.trans l)
    have r := (a.before (t := i) fun z w => e.2 z (w.trans_le l)).1
    have s := (b.before (t := i) fun z w => u.2 z (w.trans_le l)).1
    refine le_antisymm (a i (q i) ⟨fun z w => (eq z w).trans_lt (s.1 _ w),?_⟩).2
      (b i (p i) ⟨fun z w => (eq z w).symm.trans_lt (r.1 _ w),?_⟩).2
    · intro z w
      exact (agree eq w).trans ((s.2 _ w).trans (j z (fun m => (w m).trans_le l)).symm)
    · intro z w
      exact (agree eq w).symm.trans ((r.2 _ w).trans (j z (fun m => (w m).trans_le l)))
  exact e.1.symm.trans ((g t le_rfl).trans u.1)

theorem level (hi : Ic.omega M ≤ v) (hc : Ic.mk M C ≤ v) (t : v.succ.V)
    {g : W → Fn M v.succ.V W} (dg : Df M g) (a : ∀ x, path f x (g x)) :
    num M (fun x => First (g x) x t) ≤ v.exp := by
  let L (x : W) (s : Fin n → Below t) := paint f (g x) x (Subtype.val ∘ s)
  have z : Df M (fun z : W × (Fin n → Below t) => Subtype.val ∘ z.2) :=
    Df.postcompose Df.snd' (by fun_prop)
  have d : Df M (fun z : W × (Fin n → Below t) => L z.1 z.2) := by
    unfold L paint
    exact Df.app (Df.const _) (Df.snocTuple (z.evalTuple (dg.comp Df.fst')) Df.fst')
  let F : W → Dye M (Below t) C n := fun x => ⟨L x,d.sec x⟩
  have df : Df M F := Df.lam d _
  refine (bound_num (p := fun x => First (g x) x t) (by unfold First; fun_prop) df ?_).trans
    (Ic.fn_le hi (tuple_le hi (Ic.lt_succ_iff.mp (Ic.below_lt t)) n) (hc.trans (Ic.lt_exp _).le))
  intro x hx y hy w
  refine compare (a x) (a y) hx hy fun s hs => ?_
  let b : Fin n → Below t := fun i => ⟨s i,hs i⟩
  exact congrArg (fun u : Dye M (Below t) C n => u b) w

theorem long_path (hi : Ic.omega M ≤ v) (hc : Ic.mk M C ≤ v)
    (hw : v.exp < Ic.mk M W) (f : Dye M W C (n+1)) :
    ∃ (y : W) (p : Fn M v.succ.V W), StrictMono p ∧
      ∀ a i, prior a i → paint f p (p i) a = paint f p y a := by
  obtain ⟨g,d,h⟩ := forest f v.succ.V
  by_cases a : ∃ y, ∀ i, g y i ≠ y
  · obtain ⟨y,e⟩ := a
    have m (i) := ((h y).before (t := i) (fun j _ => e j)).1
    exact ⟨y,g y,fun i j l => (m j).1 i l,fun _ i => (m i).2 _⟩
  push Not at a
  refine False.elim (hw.not_ge ?_)
  rw [← num_all]
  refine num_cover (hi.trans (Ic.lt_exp _).le) (p := fun _ : v.succ.V => True) (by fun_prop)
    (by fun_prop) (R := fun i x => First (g x) x i) (by unfold First; fun_prop)
    (num_all.trans_le ((Ic.mk_V _).trans_le (Ic.succ_le.mpr (Ic.lt_exp _))))
    (fun t _ => level hi hc t d h) ?_
  intro x _
  obtain ⟨i,e,l⟩ := IWO.min (M := M) (p := fun i => g x i = x) (by fun_prop) (a x)
  exact ⟨i,trivial,e,fun j r z => r.not_ge (l j z)⟩

end
end Puente.ER
