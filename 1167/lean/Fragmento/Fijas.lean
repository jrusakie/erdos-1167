import Fragmento.Critica

/-! Bounded closure for the prior levels. All the intermediate fixed
sets have size below k. Only the displayed tower uses larger powers. -/
namespace Puente.Sky.Room
open Filter Trace Prepare
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {t : Sky k} {x y : M} {d : ℕ}

theorem fix_subset (f : t.Room d) (h : t.Fixed x) (g : incl y x) : t.Fixed y :=
  ⟨f.subset h.mem g,g.card.trans_lt h.small,fun _ e => h.point _ (g _ e)⟩

theorem fix_un (f : t.Room d) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc) :
    t.Fixed (Puente.un x y) :=
  ⟨f.join h.mem g.mem,hi.un_lt h.small g.small,fun a e => (mem_un.mp e).elim (h.point a) (g.point a)⟩

theorem fix_pow (f : t.Room d) (h : t.Fixed x) (hi : k.Inacc) : t.Fixed (Puente.pow x) :=
  ⟨f.power_small h.mem h.small,hi.pow_lt h.small,fun _ e => (f.fix_subset h (mem_pow.mp e)).fix⟩

theorem fix_space (f : t.Room d) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc) :
    t.Fixed (pairSpace x y) := f.fix_pow (f.fix_pow (f.fix_un h g hi) hi) hi

theorem fix_coords (f : t.Room d) (h : t.Fixed x) (hi : k.Inacc) (n : ℕ) :
    t.Fixed (Prepare.coords n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Prepare.coords,Function.iterate_succ_apply']
    exact f.fix_pow ih hi

theorem emptySet (g : t.Room d) (e : k.set ε t.Y) : (Puente.emp : M) ε t.Y :=
  g.subset e (incl.empty _)

theorem bit (g : t.Room d) (e : k.set ε t.Y) (b : Prop) : (cd b : M) ε t.Y := by
  rcases bit_shape (M := M) b with l|l
  · rw [l]; exact g.emptySet e
  · rw [l]; exact g.pair (g.emptySet e) (g.emptySet e)

theorem bits (g : t.Room d) (e : k.set ε t.Y) (hi : k.Inacc) : t.Fixed (all M Prop) := by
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

theorem bit_code (g : t.Room d) (e : k.set ε t.Y) (hi : k.Inacc) (b : Prop) :
    ∀ᶠ s in t.D, pi s.val (cd b) = cd b :=
  (g.bits e hi).point _ (mem_all b)

theorem fix_rect (f : t.Room d) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc) :
    t.Fixed (rectangle x y) :=
  f.fix_subset (f.fix_space h g hi) (rectangle_sub _ _)

theorem fix_pool (f : t.Room d) (h : t.Fixed x) (g : t.Fixed y) (hi : k.Inacc)
    (e : k.set ε t.Y) : t.Fixed (Prepare.pool x y) :=
  f.fix_subset (f.fix_pow (f.fix_rect h (f.fix_rect g (f.bits e hi) hi) hi) hi) (pool_sub _ _)


theorem coords (g : t.Room d) (n : ℕ) (l : n ≤ d) : Prepare.coords n k.set ε t.Y := by
  induction n with
  | zero => exact g.top
  | succ n ih =>
    rw [Prepare.coords,Function.iterate_succ_apply']
    apply g.H.powers g.inf (ih (by omega))
    have m := k.tower_mono l
    rw [Ic.tower,Prepare.coords,Function.iterate_succ_apply'] at m
    exact m

theorem coords_in (g : t.Room d) (n : ℕ) (l : n ≤ d+1) :
    incl (Prepare.coords n k.set) t.Y := by
  cases n with
  | zero => exact fun _ a => t.trans g.top a
  | succ n =>
    rw [Prepare.coords,Function.iterate_succ_apply']
    exact g.subsets (g.coords n (by omega))

theorem coords_eq (g : t.Room d) (n : ℕ) (l : n ≤ d+1) :
    ∀ᶠ s in t.D, pi s.val (Prepare.coords n k.set) = Prepare.coords n (pi s.val k.set) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [t.power_in (g.subsets (g.coords n (by omega))),ih (by omega)] with s a b
    simp only [Prepare.coords,Function.iterate_succ_apply'] at *
    rw [a,b]

end
end Puente.Sky.Room
