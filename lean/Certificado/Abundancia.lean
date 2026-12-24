import Certificado.Lexico

/-!
The successor case with several infinite targets. We only have to
reduce one target to a regular cardinal to apply the general pivot.
-/
namespace Puente.Partition
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l v t : Ic M} {k : Γ → Ic M}

omit [Founded M] [Cod M Γ] [Small M Γ] in
theorem lower_low (low : ∀ i, Ic.nat M 3 ≤ k i) (a : Γ) (hi : Ic.omega M ≤ t) :
    ∀ i, Ic.nat M 3 ≤ retarget k a t i := by
  intro i
  by_cases e : i = a
  · simpa [retarget,e] using (Ic.nat_lt_omega M 3).le.trans hi
  · simpa [retarget,e] using low i

omit [Small M Γ] in
theorem lowered (hi : Ic.omega M ≤ l) (low : ∀ i, Ic.nat M 3 ≤ k i)
    (a b : Γ) (ne : a ≠ b) (hb : Ic.omega M ≤ k b) (reg : t.Regular)
    (le : t ≤ k a) (bad : Fails l 2 (retarget k a t)) : Fails l.exp 3 (Next k) := by
  have ha : (retarget k a t a).Regular := by simpa [retarget] using reg
  have hb' : Ic.omega M ≤ retarget k a t b := by simpa [retarget,ne.symm] using hb
  refine (cond_a hi (lower_low low a reg.inf) a b ne ha hb' bad).mono fun i => Ic.plus_mono ?_
  by_cases e : i = a
  · simpa [retarget,e] using le
  · simp [retarget,e]

theorem fresh [Nonempty Γ] {p : t.V → Γ → Prop}
    (dp : Df M (fun z : t.V × Γ => p z.1 z.2)) (h : ∀ i, t ≤ num M (p i)) :
    ∃ j : t.V → Γ, Df M j ∧ Function.Injective j ∧ ∀ i, p i (j i) := by
  let R (i : t.V) (f : Fn M t.V Γ) (y : Γ) := p i y ∧ ∀ x, x < i → f x ≠ y
  have step (i : t.V) (f : Fn M t.V Γ) : ∃ y, R i f y := by
    by_contra! h'
    refine (not_le.mpr (Ic.V_lt i)) ((h i).trans (num_range
      (by fun_prop) (by fun_prop) f.df ?_))
    intro y hy
    by_contra n
    exact h' y ⟨hy,fun x l e => n ⟨x,l,e⟩⟩
  obtain ⟨j,hj⟩ := IWO.choices (Classical.arbitrary Γ) (Q := fun _ _ => True) (R := R)
    (by fun_prop) (by unfold R; simp only [ne_eq]; fun_prop)
    (fun i f g e y h => ⟨h.1,fun x l => by rw [← e _ l]; exact h.2 x l⟩)
    (fun i f _ => (step i f).imp fun _ h => ⟨trivial,h⟩)
  refine ⟨_,j.df,?_,fun i => (hj i).2.1⟩
  intro x y e
  rcases lt_trichotomy x y with l|l|l
  · exact ((hj y).2.2 x l e).elim
  · exact l
  · exact ((hj x).2.2 y l e.symm).elim

theorem successor_many [Nonempty Γ] (sing : t.Singular)
    (low : ∀ i, Ic.nat M 3 ≤ k i) (dk : Df M k)
    (h : ∀ v, Ic.omega M ≤ v → v < t → t.cf ≤ num M (fun i => v < k i)) :
    Fails t.succ.exp 3 (Next k) := by
  obtain ⟨c,b,dc,db,hb,bound⟩ := segment_colour sing
  have hci := Ic.cf_inf sing.inf
  obtain ⟨j,dj,ij,hj⟩ := fresh (t := t.cf) (p := fun i y => b i < k y)
    (by fun_prop) (fun i => h _ (hb i).1 (hb i).2)
  have := t.succ.V_pos (sing.inf.trans t.lt_succ.le)
  obtain ⟨f,df,hf⟩ := col2 dc
  obtain ⟨a⟩ := t.cf.V_pos hci
  obtain ⟨a',lt⟩ := Ic.V_gt hci a
  let u (i : t.cf.V) := (b i).succ
  have neg : Fails t.succ 2 u := by
    refine ⟨f,df,?_⟩
    intro i X dx big hom
    exact (not_le.mpr (b i).lt_succ) (big.trans (bound i X dx (fun x hx y hy xy =>
      (hf _ _ xy).symm.trans (hom2_iff.mp hom x hx y hy xy))))
  refine lowered (sing.inf.trans t.lt_succ.le) low (j a) (j a') (ij.ne lt.ne)
    ((hb a').1.trans (hj a').le) (Ic.regular_succ (hb a).1) (Ic.succ_le.mpr (hj a))
    (neg.rename dj ij ?_ ?_)
  · intro i
    by_cases e : i = a
    · simp [retarget,e,u]
    · simpa [retarget,ij.ne e,u] using Ic.succ_le.mpr (hj i)
  · intro i
    exact (Ic.nat_mono.mpr (show 2 ≤ 3 by decide)).trans
      (lower_low low (j a) ((hb a).1.trans (Ic.lt_succ _).le) i)

end
end Puente.Partition
