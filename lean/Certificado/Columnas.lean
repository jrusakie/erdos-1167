import Certificado.Matrices

/-! Scheduling each injection into every sufficiently high stage.
At each stage and index only a small set of injections is due. -/
namespace Puente.Transversal
open StdTypes Set Puente.Partition
noncomputable section
variable {M : Type} [SetModel M] {t v : Ic M}

abbrev Column (t : Ic M) := Fn M t.V t.succ.V
abbrev Batch (t : Ic M) := Fn M (Column t) Prop

structure Schedule (t : Ic M) (m : t.cf.V → Ic M) (K : t.succ.V → t.cf.V → Batch t) : Prop where
  dm : Df M m
  dK : Df M (fun z : t.succ.V × t.cf.V => K z.1 z.2)
  bounds : ∀ i, Ic.omega M ≤ m i ∧ m i < t
  size : ∀ z i, num M (K z i) ≤ m i
  injective : ∀ z i g, K z i g → Function.Injective g
  prior : ∀ z i g, K z i g → ∀ x, g x < z
  due : ∀ g : Column t, Function.Injective g → ∃ b, ∀ z, b < z → ∃ i, K z i g

theorem projection_high (hi : Ic.omega M < t) :
    ∃ q : t.V → t.cf.V, Df M q ∧ ∀ i, num M (fun x => q x = i) < t := by
  obtain ⟨s,ds,h⟩ := Ic.cofinal_map hi.le
  obtain ⟨q,dq,hq⟩ := choice (M := M) (R := fun x i => x ≤ s i) (by fun_prop) h
  refine ⟨q,dq,fun i => (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt (Ic.le_small hi (s i))⟩
  intro x e
  exact e ▸ hq x

theorem schedule (lc : ArithmeticAt t) :
    ∃ m K, Schedule t m K := by
  have sm : Ic.mk M (Column t) ≤ Ic.mk M t.succ.V := by
    refine (Ic.fn_le lc.high.le (Ic.mk_V _).le ?_).trans_eq (lc.sch.trans (Ic.mk_V _).symm)
    exact (Ic.mk_V _).trans_le lc.sch.ge
  obtain ⟨u,du,iu⟩ := Ic.mk_le.mp sm
  obtain ⟨p,dp,hp⟩ := segments lc.high.le
  obtain ⟨q,dq,hq⟩ := projection_high lc.high
  let m (i : t.cf.V) := max (Ic.omega M) (num M (fun x => q x = i))
  let K (z : t.succ.V) (i : t.cf.V) : Batch t := ⟨fun g =>
    Function.Injective g ∧ (∀ x, g x < z) ∧ u g < z ∧ q (p z (u g)) = i,by
      unfold Function.Injective; fun_prop⟩
  have dK : Df M (fun z : t.succ.V × t.cf.V => K z.1 z.2) := by
    unfold K; apply Df.lam; unfold Function.Injective; fun_prop
  refine ⟨m,K,by unfold m; fun_prop,dK,fun i => ⟨le_max_left _ _,max_lt lc.high (hq _)⟩,
    ?_,fun _ _ _ h => h.1,fun _ _ _ h => h.2.1,?_⟩
  · intro z i
    exact (num_inj (K z i).df (by fun_prop : Df M (fun x => q x = i))
      (f := fun g => p z (u g)) (by fun_prop) (fun _ h => h.2.2.2)
      (fun _ a _ b e => iu (hp z _ a.2.2.1 _ b.2.2.1 e))).trans (le_max_right _ _)
  · intro g ig
    obtain ⟨b,hb⟩ := (Ic.regular_next lc.high.le).bdd_map ((Ic.mk_V _).trans_lt t.lt_succ) g.df
    refine ⟨max b (u g),fun z l => ⟨_,ig,fun x => (hb x).trans ((le_max_left _ _).trans_lt l),
      (le_max_right _ _).trans_lt l,rfl⟩⟩

abbrev Bound (t : Ic M) := Fn M t.succ.V Prop

theorem select (lc : ArithmeticAt t) (hi : Ic.omega M ≤ v) (vt : v < t)
    (z : t.succ.V) (K : Batch t) (sm : num M K ≤ v)
    (inj : ∀ g, K g → Function.Injective g) (prior : ∀ g, K g → ∀ x, g x < z)
    {R : t.succ.V → t.succ.V → Prop} (dR : Df M (fun z : t.succ.V × t.succ.V => R z.1 z.2))
    (irr : ∀ x, ¬ R x x) (bd : ∀ y, num M (fun x => R x y) ≤ v) :
    ∃ B : Bound t, num M B ≤ v ∧ (∀ y, B y → y < z) ∧
      (∀ x y, B x → B y → ¬ R x y) ∧ ∀ g, K g → ∃ x, B (g x) := by
  have : Fact (Df M K.toFun) := ⟨K.df⟩
  rw [num_sub] at sm
  obtain ⟨a,da,h⟩ := independent lc hi vt sm
    (g := fun i => i.val.toFun) (by fun_prop) (fun i => inj _ i.property) dR bd
  let e (i : {g // K g}) := i.val (a i)
  have de : Df M e := by unfold e; fun_prop
  have dr := df_range de
  refine ⟨⟨fun x => x ∈ range e,dr⟩,?_,?_,?_,?_⟩
  · exact (num_range (p := fun _ => True) (by fun_prop) dr de (by
      rintro _ ⟨i,rfl⟩; exact ⟨i,trivial,rfl⟩)).trans (num_all.trans_le sm)
  · rintro _ ⟨i,rfl⟩
    exact prior _ i.property _
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    by_cases ij : i = j
    · subst j; exact irr _
    · exact h i j ij
  · intro g hg
    exact ⟨a ⟨g,hg⟩,⟨g,hg⟩,rfl⟩

end
end Puente.Transversal
