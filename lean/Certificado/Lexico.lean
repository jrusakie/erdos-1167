import Certificado.Estable

/-! The two-colour relation of Lemma 1.4(a) by restrictions on a scale. -/
namespace Puente.Lex
open StdTypes Dlt Set Puente.Partition
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ]
  {l : Ic M} {k : Γ → Ic M}

theorem restrictions (ch : CHolds M) (sing : l.Singular) :
    ∃ h : l.succ.V → l.cf.V → Pt M l.V, Df M (fun z : l.succ.V × l.cf.V => h z.1 z.2) ∧
      (∀ x y, (∀ j, h x j = h y j) → x = y) ∧
      ∀ j, num M (fun a => ∃ x, h x j = a) < l := by
  obtain ⟨s,ds,_,co⟩ := Ic.scale sing.inf
  have sm : Ic.mk M l.succ.V ≤ Ic.mk M (Pt M l.V) := by
    rw [mk_pt,Ic.mk_V,Ic.mk_V,ch _ sing.inf]
  obtain ⟨u,du,iu⟩ := Ic.mk_le.mp sm
  let h (x : l.succ.V) (j : l.cf.V) : Pt M l.V :=
    ⟨fun i => if i ≤ s j then u x i else false,by fun_prop⟩
  have dh : Df M (fun z : l.succ.V × l.cf.V => h z.1 z.2) := by unfold h; apply Df.lam; fun_prop
  refine ⟨h,dh,?_,?_⟩
  · intro x y he
    refine iu (Fn.ext' fun i => ?_)
    obtain ⟨j,l⟩ := co i
    simpa [h,l] using congrFun (congrArg Fn.toFun (he j)) i
  · intro j
    have d : Fact (Df M (fun i => i ≤ s j)) := ⟨by fun_prop⟩
    let R (p : Pt M l.V) : Pt M {i // i ≤ s j} := ⟨fun i => p i.val,by fun_prop⟩
    have dr : Df M R := by unfold R; apply Df.lam; fun_prop
    have bound : Ic.mk M (Pt M {i // i ≤ s j}) < l := by
      rw [mk_pt,← num_sub]
      exact Ic.strong ch sing (Ic.V_le sing.inf _)
    refine (bound_num (by fun_prop) dr ?_).trans_lt bound
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    refine Fn.ext' fun i => ?_
    by_cases b : i ≤ s j
    · exact congrFun (congrArg Fn.toFun eq) ⟨i,b⟩
    · simp [h,b]

theorem two (ch : CHolds M) (sing : l.Singular) (a b : Γ) (ne : a ≠ b)
    (ha : l.succ ≤ k a) (hb : l.cf.succ ≤ k b) (low : ∀ i, Ic.nat M 2 ≤ k i) :
    Fails l.succ 2 k := by
  obtain ⟨h,dh,inj,small⟩ := restrictions ch sing
  have := l.succ.V_pos (sing.inf.trans l.lt_succ.le)
  let L (x y : l.succ.V) := ∃ j, (∀ i, i < j → h x i = h y i) ∧ h x j < h y j
  have dl : Df M (fun z : l.succ.V × l.succ.V => L z.1 z.2) := by unfold L; fun_prop
  let g (x y : l.succ.V) := by classical exact if L x y then a else b
  obtain ⟨f,df,hf⟩ := col2 (M := M) (g := g) (by unfold g; fun_prop)
  refine ⟨f,df,?_⟩
  intro i X dx big hom
  have edge (x y : l.succ.V) (hx : x ∈ X) (hy : y ∈ X) (l : x < y) : g x y = i :=
    (hf x y l).symm.trans (hom2_iff.mp hom _ hx _ hy l)
  by_cases ia : i = a
  · subst i
    obtain ⟨e,de,m,he⟩ := IWO.inside dx (ha.trans big)
    suffices ∃ x y, x < y ∧ ∀ j, h (e x) j = h (e y) j by
      obtain ⟨x,y,l,eq⟩ := this
      exact (m l).ne (inj _ _ eq)
    refine stable (Ic.regular_succ sing.inf) ((Ic.mk_V _).trans_lt (sing.lt.trans l.lt_succ))
      (f := fun x j => h (e x) j) (by fun_prop) fun j => .inr ⟨?_,?_⟩
    · exact (num_mono (by fun_prop) (by fun_prop) (fun _ ⟨x,hx⟩ => ⟨e x,hx⟩)).trans_lt
        ((small j).trans l.lt_succ)
    · intro x y xy pre
      have ex : L (e x) (e y) := by
        by_contra n
        exact ne (by simpa [g,n] using (edge _ _ (he x) (he y) (m xy)).symm)
      obtain ⟨p,hp,u⟩ := ex
      rcases lt_trichotomy p j with b|rfl|b
      · exact (u.ne (pre p b)).elim
      · exact u.le
      · exact (hp j b).le
  · have ib : i = b := by
      obtain ⟨p,m,hp⟩ := few dx ((low i).trans big)
      have eq := edge _ _ (hp 0) (hp 1) (m (by decide))
      unfold g at eq
      split_ifs at eq
      · exact (ia eq.symm).elim
      · exact eq.symm
    subst i
    obtain ⟨e,de,m,he⟩ := IWO.inside dx (hb.trans big)
    suffices ∃ x y, x < y ∧ ∀ j, h (e x) j = h (e y) j by
      obtain ⟨x,y,l,eq⟩ := this
      exact (m l).ne (inj _ _ eq)
    refine stable (Ic.regular_succ (Ic.cf_inf sing.inf)) ((Ic.mk_V _).trans_lt l.cf.lt_succ)
      (f := fun x j => h (e x) j) (by fun_prop) fun j => .inl ?_
    intro x y xy pre
    by_contra! gt
    have l : L (e x) (e y) := ⟨j,pre,gt⟩
    exact ne (by simpa [g,l] using edge _ _ (he x) (he y) (m xy))

end
end Puente.Lex
