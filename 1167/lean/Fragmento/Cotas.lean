import Fragmento.Cierre

/-! A uniform hereditary bound for the preparation. Include *all*
conditions in the starting set. A term refers to an earlier condition,
so all descendants of one condition lie in fixed finitely many layers.
No iteration over the external predecessors of an ordinal is used. -/
namespace Puente.Bounded
open Prepare
noncomputable section
variable {M : Type} [SetModel M] {k b : Ic M} {x y z D : M}

theorem Bound.ofSupport (hk : Ic.omega M < k) (kb : k < b) (hb : StrongLimit b)
    {X : M} (e : Ic.card X = b) (s : Supports k (El X)) :
    Bound k b := by
  refine ⟨hk,kb,hb,fun Y l => Supports.measure ?_⟩
  apply s.mono
  rw [Ic.mk_el,Ic.mk_el,e]
  exact l

def grow (D : M) : ℕ → M
  | 0 => D
  | n+1 => un (grow D n) (pow (grow D n))

theorem grow_le {n m : ℕ} (e : n ≤ m) : incl (grow D n) (grow D m) := by
  induction e with
  | refl => exact incl.refl _
  | step _ ih => exact ih.trans (incl.left _ _)

theorem grow_base (n : ℕ) : incl D (grow D n) := grow_le (Nat.zero_le n)

theorem grow_lt (u : Bound k b) (h : Ic.card D < b) (n : ℕ) : Ic.card (grow D n) < b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let j := max (Ic.omega M) (Ic.card (pow (grow D n)))
    have hj : j < b := max_lt (u.uncountable.trans u.strict) (u.limit.pow ih)
    have l : Ic.card (grow D n) ≤ Ic.card (pow (grow D n)) :=
      (Ic.lt_exp _).le.trans_eq (Ic.exp_eq _)
    exact (Ic.card_un (le_max_left _ _) (l.trans (le_max_right _ _)) (le_max_right _ _)).trans_lt hj

theorem grow_trans {n : ℕ} (h : ∀ x, x ε D → incl x (grow D n)) :
    TransSet (grow D n) := by
  have g : ∀ m, m ≤ n → ∀ x, x ε grow D m → incl x (grow D n) := by
    intro m
    induction m with
    | zero => exact fun _ => h
    | succ m ih =>
      intro e x w
      rcases mem_un.mp w with l|l
      · exact ih (Nat.le_of_succ_le e) x l
      · exact (show incl x (grow D m) from mem_pow.mp l).trans (grow_le (Nat.le_of_succ_le e))
  exact fun {_ _} a b => g _ le_rfl _ a _ b

def Fits (D x : M) := ∃ n, incl x (grow D n)
theorem fit_base (e : incl x D) : Fits D x := ⟨0,e⟩

theorem Fits.powers (h : Fits D x) : Fits D (pow x) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n+1,e.pow.trans (incl.right _ _)⟩

theorem Fits.union (a : Fits D x) (c : Fits D y) : Fits D (un x y) := by
  obtain ⟨n,e⟩ := a
  obtain ⟨m,f⟩ := c
  exact ⟨max n m,(e.trans (grow_le (le_max_left _ _))).join (f.trans (grow_le (le_max_right _ _)))⟩

theorem Fits.pairs (a : Fits D x) (c : Fits D y) : Fits D (pairSpace x y) :=
  (a.union c).powers.powers

theorem fit_bits (D : M) : Fits D (all M Prop) := by
  obtain ⟨n,e⟩ := (fit_base (incl.refl D)).powers.powers
  refine ⟨n,fun x hx => e _ ?_⟩
  obtain ⟨p,rfl⟩ := of_mem_all hx
  rcases Sky.bit_shape (M := M) p with f|f
  · rw [f]; exact mem_pow.mpr (incl.empty _)
  · rw [f]
    refine mem_pow.mpr fun y hy => ?_
    rw [mem_one.mp hy]
    exact mem_pow.mpr (incl.empty _)

theorem Fits.coords (e : Fits D x) (n : ℕ) : Fits D (Prepare.coords n x) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [Prepare.coords,Function.iterate_succ_apply']
    exact ih.powers

theorem coords_sub (e : incl x y) (n : ℕ) :
    incl (Prepare.coords n x) (Prepare.coords n y) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    simp only [Prepare.coords,Function.iterate_succ_apply']
    exact ih.pow

theorem pair_sub {u v : M} (e : incl x u) (f : incl y v) :
    incl (pairSpace x y) (pairSpace u v) :=
  ((e.trans (incl.left u v)).join (f.trans (incl.right u v))).pow.pow

end
end Puente.Bounded
