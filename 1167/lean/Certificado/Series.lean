import Certificado.Bloques

/-! A coded family of blocks with all edges between each two blocks constant. -/
namespace Puente.Partition
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l b : Ic M} {k : Γ → Ic M} {f : Finset l.V → Γ} {t : l.cf.V → Ic M}

theorem series (ch : CHolds M) (sing : l.Singular) (hc : Ic.mk M Γ < l)
    (a : Γ) (dt : Df M t) (ht : ∀ i, Ic.omega M ≤ t i) (tl : ∀ i, t i < l)
    (top : ∀ i j, j ≠ a → k j ≤ t i) (bad : Bad k 2 f) :
    ∃ B : Fn M l.cf.V (Block l), ∀ i, (t i < num M (B i) ∧ num M (B i) < l ∧ Together f a (B i)) ∧
      Incoming f (fun x => ∃ j, j < i ∧ B j x) (B i) := by
  have df := bad.1
  let Q (i : l.cf.V) (B : Block l) := t i < num M B ∧ num M B < l ∧ Together f a B
  let R (i : l.cf.V) (p : Fn M l.cf.V (Block l)) (B : Block l) :=
    Incoming f (fun x => ∃ j, j < i ∧ p j x) B
  refine IWO.choices (Q := Q) (R := R) (⟨fun _ => False,by fun_prop⟩ : Block l)
    (by unfold Q Together; fun_prop) (by unfold R Incoming; simp only [ne_eq]; fun_prop) ?_ ?_
  · rintro i p q eq B h x ⟨j,l,hj⟩
    exact h x ⟨j,l,by rw [eq j l]; exact hj⟩
  · intro i p h
    let D (x : l.V) := ∃ j, j < i ∧ p j x
    have dD : Df M D := by unfold D; fun_prop
    have u : num M D < l := num_cover_lt sing.gt (p := fun j => j < i) (by fun_prop) dD
      (R := fun j => (p j).toFun) (by fun_prop) (Ic.V_lt _) (fun j l => (h j l).2.1) (fun _ h => h)
    obtain ⟨B,h₁,h₂,h₃,h₄⟩ := one_block ch sing hc a (ht i) (tl i) (top i) bad dD u
    exact ⟨B,⟨h₁,h₂,h₃⟩,h₄⟩

structure ArrayBlocks (f : Finset l.V → Γ) (a : Γ) (t : l.cf.V → Ic M)
    (B : Fn M l.cf.V (Block l)) (r : Fn M l.cf.V l.V) where
  size : ∀ i, t i < num M (B i)
  rep : ∀ i, B i (r i)
  same : ∀ i, Together f a (B i)
  cross : ∀ i j, i < j → ∀ x, B i x → ∀ y, B j y → x ≠ y ∧ f {x,y} = f {r i,r j}

theorem rectangles (ch : CHolds M) (sing : l.Singular) (hc : Ic.mk M Γ < l)
    (a : Γ) (dt : Df M t) (ht : ∀ i, Ic.omega M ≤ t i) (tl : ∀ i, t i < l)
    (vec : ∀ i, Ic.mk M (Fn M l.cf.V Γ) ≤ t i)
    (top : ∀ i j, j ≠ a → k j ≤ t i) (bad : Bad k 2 f) :
    ∃ (B : Fn M l.cf.V (Block l)) (r : Fn M l.cf.V l.V), ArrayBlocks f a t B r := by
  obtain ⟨C,hC⟩ := series ch sing hc a dt ht tl top bad
  have df := bad.1
  obtain ⟨u,du,hu⟩ := choice (M := M) (R := fun i y => C i y) (by fun_prop) (fun i =>
    count_some (X := {x | C i x}) (C i).df ((ht i).trans ((hC i).1.1.le)))
  let v (x : l.V) : Fn M l.cf.V Γ := ⟨fun j => f {x,u j},by fun_prop⟩
  have dv : Df M v := by unfold v; apply Df.lam; fun_prop
  obtain ⟨w,dw,hw⟩ := choice (M := M)
    (R := fun i c => t i < num M (fun x => C i x ∧ v x = c)) (by fun_prop) (by
      intro i
      obtain ⟨c,_,h⟩ := little_fibre (ht i) (C i).df dv (q := fun _ => True) (by fun_prop)
        (num_all.trans_le (vec i)) (fun _ _ => trivial) (hC i).1.1
      exact ⟨c,h⟩)
  let B (i : l.cf.V) : Block l := ⟨fun x => C i x ∧ v x = w i,by fun_prop⟩
  have dB : Df M B := by unfold B; apply Df.lam; fun_prop
  obtain ⟨r,dr,hr⟩ := choice (M := M) (R := fun i y => B i y) (by fun_prop) (fun i =>
    count_some (X := {x | B i x}) (B i).df ((ht i).trans ((hw i).le)))
  refine ⟨⟨B,dB⟩,⟨r,dr⟩,hw,hr,fun i x hx y hy => (hC i).1.2.2 x hx.1 y hy.1,?_⟩
  intro i j ij x hx y hy
  have ex := (hC j).2 x ⟨i,ij,hx.1⟩ y hy.1
  have er := (hC j).2 (r i) ⟨i,ij,(hr i).1⟩ (r j) (hr j).1
  have eq : f {x,u j} = f {r i,u j} :=
    congrFun (congrArg Fn.toFun (hx.2.trans (hr i).2.symm)) j
  exact ⟨ex.1,(ex.2 _ (hu j)).trans (eq.trans (er.2 _ (hu j)).symm)⟩

end
end Puente.Partition
