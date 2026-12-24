import Certificado.Subconjuntos

/-!
Definable families of small sets. The bound uses a single coded family
of injections, obtained by choice inside the given model.
-/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A B Z : Type} [SetModel M] [Cod M A] [Cod M B] [Cod M Z]
  [Small M A] [Small M B] {p : A → Prop} {q : B → Prop} {k : Ic M}

theorem num_bound (dp : Df M p) [Nonempty B] (h : num M p ≤ Ic.mk M B) :
    ∃ f : Fn M A B, ∀ x, p x → ∀ y, p y → f x = f y → x = y := by
  have : Fact (Df M p) := ⟨dp⟩
  rw [num_sub,Ic.mk_le] at h
  obtain ⟨g,dg,hg⟩ := h
  obtain ⟨f,df,hf⟩ := choose_part (M := M) (p := p)
    (R := fun x b => ∃ a : {x // p x}, a.val = x ∧ g a = b) dp (by fun_prop)
    (fun x hx => ⟨_,⟨x,hx⟩,rfl,rfl⟩)
  refine ⟨⟨f,df⟩,fun x hx y hy e => ?_⟩
  obtain ⟨a,ha,fa⟩ := hf x hx
  obtain ⟨b,hb,fb⟩ := hf y hy
  exact ha.symm.trans ((congrArg Subtype.val (hg (fa.trans (e.trans fb.symm)))).trans hb)

theorem bound_num (dp : Df M p) {f : A → B} (df : Df M f)
    (h : ∀ x, p x → ∀ y, p y → f x = f y → x = y) : num M p ≤ Ic.mk M B :=
  (num_inj (q' := fun _ => True) dp (by fun_prop) df (fun _ _ => trivial) h).trans_eq num_all

theorem num_bound_V (dp : Df M p) (hi : Ic.omega M ≤ k) (h : num M p ≤ k) :
    ∃ f : Fn M A k.V, ∀ x, p x → ∀ y, p y → f x = f y → x = y := by
  have := k.V_pos hi
  exact num_bound dp (h.trans_eq (Ic.mk_V k).symm)

theorem num_cover (hi : Ic.omega M ≤ k) (dp : Df M p) (dq : Df M q) {R : A → B → Prop}
    (dR : Df M (fun z : A × B => R z.1 z.2)) (hp : num M p ≤ k)
    (hr : ∀ a, p a → num M (R a) ≤ k) (h : ∀ b, q b → ∃ a, p a ∧ R a b) :
    num M q ≤ k := by
  by_cases ne : Nonempty A
  · have := k.V_pos hi
    have : Nonempty (Fn M B k.V) := ⟨⟨fun _ => (k.V_pos hi).some,by fun_prop⟩⟩
    obtain ⟨i,di,ei⟩ := choose_part (M := M) (R := fun b a => p a ∧ R a b) dq (by fun_prop) h
    obtain ⟨g,hg⟩ := num_bound_V dp hi hp
    obtain ⟨t,dt,ht⟩ := choose_part (M := M)
      (R := fun a (f : Fn M B k.V) => ∀ x, R a x → ∀ y, R a y → f x = f y → x = y)
      dp (by fun_prop) (fun a ha => num_bound_V (dR.sec a) hi (hr a ha))
    have emb := (Ic.mk_le.mpr (hessenberg (k.V_infinite hi))).trans_eq (Ic.mk_V _)
    apply le_trans _ emb
    refine bound_num dq (f := fun b => (g (i b),t (i b) b)) (by fun_prop) fun x hx y hy e => ?_
    have e1 := hg _ (ei x hx).1 _ (ei y hy).1 (congrArg Prod.fst e)
    have e2 : t (i x) x = t (i y) y := congrArg Prod.snd e
    rw [e1] at e2
    exact ht _ (ei y hy).1 _ (e1 ▸ (ei x hx).2) _ (ei y hy).2 e2
  · exact num_empty (fun b hb => ne ⟨(h b hb).choose⟩) _

theorem num_fibres (hi : Ic.omega M ≤ k) (dp : Df M p) {f : A → B} (df : Df M f)
    (dq : Df M q) (hq : num M q ≤ k) (h : ∀ x, p x → q (f x))
    (hf : ∀ y, q y → num M (fun x => p x ∧ f x = y) ≤ k) : num M p ≤ k :=
  num_cover hi dq dp (R := fun y x => p x ∧ f x = y) (by fun_prop) hq hf
    fun x hx => ⟨_,h _ hx,hx,rfl⟩

theorem little_fibre (hi : Ic.omega M ≤ k) (dp : Df M p) {f : A → B} (df : Df M f)
    (dq : Df M q) (hq : num M q ≤ k) (h : ∀ x, p x → q (f x)) (big : k < num M p) :
    ∃ y, q y ∧ k < num M (fun x => p x ∧ f x = y) := by
  by_contra! h'
  exact not_lt_of_ge (num_fibres hi dp df dq hq h h') big

theorem num_or {q : A → Prop} (hi : Ic.omega M ≤ k) (dp : Df M p) (dq : Df M q)
    (hp : num M p ≤ k) (hq : num M q ≤ k) : num M (fun x => p x ∨ q x) ≤ k := by
  have hu : num M (fun _ : Prop => True) ≤ k :=
    num_all.trans_le ((Ic.mk_le.mpr (Sq.of_inf (k.V_infinite hi)).prop_le).trans_eq (Ic.mk_V _))
  refine num_cover (R := fun b x => (b ∧ p x) ∨ (¬b ∧ q x)) hi (by fun_prop) (by fun_prop)
    (by fun_prop) hu (fun b _ => ?_) (fun x hx => ?_)
  · by_cases hb : b
    · simpa only [hb,true_and,not_true,false_and,or_false] using hp
    · simpa only [hb,false_and,not_false_eq_true,true_and,false_or] using hq
  · exact hx.elim (fun h => ⟨True,trivial,.inl ⟨trivial,h⟩⟩)
      fun h => ⟨False,trivial,.inr ⟨id,h⟩⟩

theorem num_or_lt [StableOmega M] {q : A → Prop} (hi : Ic.omega M ≤ k) (dp : Df M p) (dq : Df M q)
    (hp : num M p < k) (hq : num M q < k) : num M (fun x => p x ∨ q x) < k := by
  rcases hi.eq_or_lt with e|l
  · subst k
    have pfin := not_iff_not.mpr (num_inf (p := {x | p x}) dp) |>.mp (not_le.mpr hp)
    have qfin := not_iff_not.mpr (num_inf (p := {x | q x}) dq) |>.mp (not_le.mpr hq)
    exact lt_of_not_ge fun h => ((num_inf (p := {x | p x ∨ q x}) (dp.or dq)).mp h)
      ((not_not.mp pfin).union (not_not.mp qfin))
  · exact (num_or (le_max_left (Ic.omega M) (max (num M p) (num M q))) dp dq
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      (max_lt l (max_lt hp hq))

end
end Puente
