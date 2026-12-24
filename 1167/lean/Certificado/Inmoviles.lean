import Certificado.Ventanas

/-! Pointwise fixing below the critical stage. -/
namespace Puente.Sky
open Filter Trace Prepare
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {t : Sky k} {x y : M}

def Fix (t : Sky k) (x : M) := ∀ᶠ s in t.D, pi s.val x = x

@[fun_prop] theorem fix_df {f : A → M} (df : Df M f) : Df M (fun a => t.Fix (f a)) := by
  unfold Fix
  exact t.df (by fun_prop)

theorem fix_of (h : x ε t.Y) (m : Ic.card x < k) (l : ∀ a, a ε x → t.Fix a) : t.Fix x := by
  have hh : ∀ᶠ s in t.D, ∀ b, b ε s.val → b ε x → pi s.val b = b := by
    refine t.diag _ (by fun_prop) fun b _ => ?_
    by_cases g : b ε x
    · exact (show ∀ᶠ s in t.D, pi s.val b = b from l b g).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ w => (g w).elim
  unfold Fix
  filter_upwards [hh,whole h m] with s g e
  apply set_ext
  intro b
  rw [Trace.mem]
  constructor
  · rintro ⟨a,ha,u,rfl⟩
    rwa [g _ u ha]
  · intro l
    exact ⟨_,l,e _ l,(g _ (e _ l) l).symm⟩

structure Fixed (t : Sky k) (x : M) : Prop where
  mem : x ε t.Y
  small : Ic.card x < k
  point : ∀ y, y ε x → t.Fix y

theorem Fixed.fix (h : t.Fixed x) : t.Fix x := fix_of h.mem h.small h.point

theorem Fixed.subset (f : t.Full) (h : t.Fixed x) (g : incl y x) : t.Fixed y :=
  ⟨f.subset h.mem g,g.card.trans_lt h.small,fun _ e => h.point _ (g _ e)⟩

theorem Fixed.un (f : t.Full) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc) :
    t.Fixed (Puente.un x y) :=
  ⟨f.join h.mem g.mem,hi.un_lt h.small g.small,fun a e => (mem_un.mp e).elim (h.point a) (g.point a)⟩

theorem Fixed.pow (f : t.Full) (h : t.Fixed x) (hi : k.Inacc) : t.Fixed (Puente.pow x) :=
  ⟨f.powers h.mem,hi.pow_lt h.small,fun _ e => (h.subset f (mem_pow.mp e)).fix⟩

theorem Fixed.space (f : t.Full) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc) :
    t.Fixed (pairSpace x y) := (((h.un f g hi).pow f hi).pow f hi)

theorem Fixed.coords (f : t.Full) (h : t.Fixed x) (hi : k.Inacc) (n : ℕ) :
    t.Fixed (Prepare.coords n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Prepare.coords,Function.iterate_succ_apply']
    exact ih.pow f hi

theorem bit_shape (b : Prop) : (cd b : M) = emp ∨ (cd b : M) = one := by
  by_cases e : b
  · exact .inr (cd_prop.mpr e)
  · exact .inl (cd_not e)

theorem Full.emptySet (g : t.Full) (e : k.set ε t.Y) : (Puente.emp : M) ε t.Y :=
  g.subset e (incl.empty _)

theorem Full.bit (g : t.Full) (e : k.set ε t.Y) (b : Prop) : (cd b : M) ε t.Y := by
  rcases bit_shape (M := M) b with l|l
  · rw [l]; exact g.emptySet e
  · rw [l]; exact g.pair (g.emptySet e) (g.emptySet e)

theorem Full.bits (g : t.Full) (e : k.set ε t.Y) (hi : k.Inacc) : t.Fixed (all M Prop) := by
  have h : t.Fix emp := fix_of (g.emptySet e) (Ic.card_emp hi.inf) fun a z => (not_mem_emp a z).elim
  have l : t.Fix one := by
    unfold Fix
    filter_upwards [t.fine (g.emptySet e),show ∀ᶠ s in t.D, pi s.val emp = emp from h] with s m w
    unfold one
    rw [upair_eq m m,w]
  have sub : incl (all M Prop) (upair emp one) := by
    intro x hx
    obtain ⟨b,rfl⟩ := of_mem_all hx
    exact mem_upair.mpr (bit_shape b)
  refine ⟨g.subset (g.pair (g.emptySet e) (g.pair (g.emptySet e) (g.emptySet e))) sub,
    props.trans_lt hi.uncountable,fun a ha => ?_⟩
  rcases mem_upair.mp (sub _ ha) with rfl|rfl
  · exact h
  · exact l

theorem Full.bit_code (g : t.Full) (e : k.set ε t.Y) (hi : k.Inacc) (b : Prop) :
    ∀ᶠ s in t.D, pi s.val (cd b) = cd b :=
  (g.bits e hi).point _ (mem_all b)

theorem Fixed.rect (f : t.Full) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc) :
    t.Fixed (rectangle x y) :=
  (h.space f g hi).subset f (rectangle_sub _ _)

theorem Fixed.pool (f : t.Full) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc)
    (e : k.set ε t.Y) : t.Fixed (Prepare.pool x y) :=
  ((h.rect f (g.rect f (f.bits e hi) hi) hi).pow f hi).subset f (pool_sub _ _)

theorem Full.coords (g : t.Full) (hx : x ε t.Y) (n : ℕ) : Prepare.coords n x ε t.Y := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Prepare.coords,Function.iterate_succ_apply']
    exact g.powers ih

theorem Full.coords_eq (g : t.Full) (hx : x ε t.Y) (n : ℕ) :
    ∀ᶠ s in t.D, pi s.val (Prepare.coords n x) = Prepare.coords n (pi s.val x) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [t.power (g.powers (g.coords hx n)),ih] with s a b
    simp only [Prepare.coords,Function.iterate_succ_apply'] at *
    rw [a,b]

end
end Puente.Sky
