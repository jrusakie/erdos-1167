import Certificado.Cierre

/-! Maximal monochromatic subsets below each point, chosen with a
single recursion and stored with their colours. -/
namespace Puente.Partition
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {v t : Ic M} {k : Γ → Ic M} {f : Finset t.V → Γ}

def Chosen (f : Finset t.V → Γ) (a : Γ) (d : t.V) (p : Fn M t.V Prop) :=
  ∀ x, p x ↔ x < d ∧ f {x,d} ≠ a ∧
    ∀ y, y < x → p y → f {y,d} = f {x,d} → f {y,x} = f {x,d}

omit [Small M Γ] in
theorem maximal (df : Df M f) (a : Γ) :
    ∃ p : t.V → Fn M t.V Prop, Df M p ∧ ∀ d, Chosen f a d (p d) := by
  refine choice (M := M) (R := Chosen f a) (by unfold Chosen; simp only [ne_eq]; fun_prop) ?_
  intro d
  let H (x : t.V) (p : Fn M t.V Prop) := x < d ∧ f {x,d} ≠ a ∧
    ∀ y, y < x → p y → f {y,d} = f {x,d} → f {y,x} = f {x,d}
  obtain ⟨p,dp,hp⟩ := (IWO.wo (M := M) (α := t.V)).rec_ex False (H := H)
    (by unfold H; simp only [ne_eq]; fun_prop)
  refine ⟨⟨p,dp⟩,fun x => ?_⟩
  obtain ⟨dc,e⟩ := hp x
  dsimp only
  rw [e]
  unfold H
  exact and_congr_right (fun _ => and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun l => by simp [cut,l])

def record (f : Finset t.V → Γ) (df : Df M f) (p : t.V → Fn M t.V Prop) (d : t.V) :
    Fn M (t.V × Γ) Prop := ⟨fun z => p d z.1 ∧ f {z.1,d} = z.2,by fun_prop⟩

theorem record_small (a : Γ) (hi : Ic.omega M ≤ v) (hc : Ic.mk M Γ ≤ v)
    (top : ∀ i, i ≠ a → k i ≤ v.succ) (bad : Bad k 2 f)
    {p : t.V → Fn M t.V Prop} (hp : ∀ d, Chosen f a d (p d)) (d : t.V) :
    num M (record f bad.1 p d) ≤ v := by
  have df := bad.1
  let F := record f bad.1 p d
  refine num_cover hi (p := fun _ : Γ => True) (by fun_prop) F.df
    (R := fun i z => F z ∧ z.2 = i) (by fun_prop) (num_all.trans_le hc) ?_
    (fun z hz => ⟨z.2,trivial,hz,rfl⟩)
  intro i _
  let Y := {y | F (y,i)}
  have dy : Df M (fun x => x ∈ Y) := by unfold Y; fun_prop
  refine (num_inj (by fun_prop) dy (f := Prod.fst) (by fun_prop)
    (fun z h => by change F (z.1,i); rw [← h.2]; exact h.1)
    (fun _ h _ g e => Prod.ext e (h.2.trans g.2.symm))).trans ?_
  by_contra! h
  have inf := hi.trans h.le
  obtain ⟨x,hx⟩ := count_some dy inf
  have ne : i ≠ a := fun e => ((hp d x).mp hx.1).2.1 (hx.2.trans e)
  refine bad.2 i Y dy ((top i ne).trans (Ic.succ_le.mpr h)) (pairs.mpr ?_)
  have eq (x y : t.V) (hx : x ∈ Y) (hy : y ∈ Y) (l : x < y) : f {x,y} = i :=
    (((hp d y).mp hy.1).2.2 x l hx.1 (hx.2.trans hy.2.symm)).trans hy.2
  intro x hx y hy n
  rcases lt_or_gt_of_ne n with l|l
  · exact eq x y hx hy l
  · rw [Finset.pair_comm]; exact eq y x hy hx l

theorem regular_partition (reg : t.Regular) (hi : Ic.omega M ≤ v) (gap : v.succ < t)
    (pow : ShortPowers t v) (hc : Ic.mk M Γ ≤ v) (a : Γ) (ha : k a ≤ t)
    (top : ∀ i, i ≠ a → k i ≤ v.succ) (bad : Fails t 2 k) : False := by
  obtain ⟨f,bad⟩ := bad
  have df := bad.1
  obtain ⟨p,dp,hp⟩ := maximal df a
  let F := record f df p
  have dF : Df M F := by unfold F record; apply Df.lam; fun_prop
  obtain ⟨c,hc⟩ := close_labels reg hi gap pow hc dF (record_small a hi hc top bad hp)
    (fun i z h => ((hp i _).mp h.1).1)
  let Y := {x | F x = c}
  have dy : Df M (fun x => x ∈ Y) := by unfold Y; fun_prop
  have edge (x y : t.V) (hx : x ∈ Y) (hy : y ∈ Y) (xy : x < y) : f {x,y} = a := by
    have same (z : t.V × Γ) : F y z = F x z :=
      congrFun (congrArg Fn.toFun (show F y = F x from Eq.trans hy (Eq.symm hx))) z
    by_contra ne
    have m : p y x := (hp y x).mpr ⟨xy,ne,fun z _ hz eq => by
      have l : F x (z,f {x,y}) := (same _).mp ⟨hz,eq⟩
      exact l.2⟩
    have l : F x (x,f {x,y}) := (same _).mp ⟨m,rfl⟩
    exact (lt_irrefl x) ((hp x x).mp l.1).1
  refine bad.2 a Y dy (ha.trans hc) (pairs.mpr ?_)
  intro x hx y hy n
  rcases lt_or_gt_of_ne n with l|l
  · exact edge _ _ hx hy l
  · rw [Finset.pair_comm]; exact edge _ _ hy hx l

end
end Puente.Partition
