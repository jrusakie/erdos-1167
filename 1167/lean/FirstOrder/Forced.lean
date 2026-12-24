import FirstOrder.Sentence
import ForcingToolkit.Basics

/-!
# What it means that a condition forces the parts of `Q`

`sys P` is the forcing extension of the universe of Lean by the partial order `P` (`vendor/ForcingToolkit`). Every formula of `FirstOrder/Sentence.lean` is unfolded once;
after this file the formulas are not needed any more.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176 Erdos1176.Force Erdos1176.Force.Fn Erdos1176.Force.Tk
set_option linter.unusedSectionVars false

namespace Erdos1167.FO
universe u
variable {P : Type u} [PartialOrder P] [OrderTop P]

noncomputable section

/-- `f` is an injection from `a` into `b`. -/
def Inj (p : P) (f a b : (sys P).Name) : Prop := (sys P).Forces ![f, a, b] p (SetLanguage.injection 0 1 2)

def TwoF (p : P) (a : (sys P).Name) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ x : (sys P).Name, (sys P).atomic.MemF r x a ∧ ∀ q' ≤ r, ∃ r' ≤ q', ∃ y : (sys P).Name, (sys P).atomic.MemF r' y a ∧
    ∀ q'' ≤ r', ¬ (sys P).atomic.EqF q'' x y

def PowF (p : P) (a L : (sys P).Name) : Prop :=
  ∀ x : (sys P).Name, (∀ q ≤ p, (sys P).atomic.MemF q x a → (sys P).SubsetF q x L) ∧ (∀ q ≤ p, (sys P).SubsetF q x L → (sys P).atomic.MemF q x a)

def SizeF (p : P) (k s : (sys P).Name) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ f : (sys P).Name, Inj r f k s ∧ ∀ y : (sys P).Name, ∀ r' ≤ r, (sys P).atomic.MemF r' y s →
    ∀ q' ≤ r', ∃ r'' ≤ q', ∃ x : (sys P).Name, (sys P).atomic.MemF r'' x k ∧ App r'' f x y

def ColF (p : P) (F X k Γ : (sys P).Name) : Prop :=
  ∀ s : (sys P).Name, ∀ q ≤ p, (sys P).SubsetF q s X ∧ SizeF q k s → ∀ q' ≤ q, ∃ r ≤ q', ∃ i : (sys P).Name, (sys P).atomic.MemF r i Γ ∧
    ∀ j : (sys P).Name, (∀ r' ≤ r, App r' F s j → (sys P).atomic.EqF r' j i) ∧ (∀ r' ≤ r, (sys P).atomic.EqF r' j i → App r' F s j)

def HomF (p : P) (F Y k i : (sys P).Name) : Prop :=
  ∀ s : (sys P).Name, ∀ q ≤ p, (sys P).SubsetF q s Y ∧ SizeF q k s → App q F s i

/-- There is an injection from `T` into `Y`. -/
def InjsF (p : P) (T Y : (sys P).Name) : Prop := ∀ q ≤ p, ∃ r ≤ q, ∃ f : (sys P).Name, Inj r f T Y

/-- There is an injection from `T` into `Y` that is not onto. -/
def Injs1F (p : P) (T Y : (sys P).Name) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ f : (sys P).Name, Inj r f T Y ∧ ∀ q' ≤ r, ∃ r' ≤ q', ∃ y : (sys P).Name, (sys P).atomic.MemF r' y Y ∧
    ∀ x : (sys P).Name, ∀ q'' ≤ r', (sys P).atomic.MemF q'' x T → ∀ r'' ≤ q'', ¬ App r'' f x y

/-- The arrow relation; `J` is `InjsF` or `Injs1F`. -/
def ArrF (J : P → (sys P).Name → (sys P).Name → Prop) (p : P) (X k Γ T : (sys P).Name) : Prop :=
  ∀ F : (sys P).Name, ∀ q ≤ p, ColF q F X k Γ → ∀ q' ≤ q, ∃ r ≤ q', ∃ i : (sys P).Name, (sys P).atomic.MemF r i Γ ∧ ∀ q'' ≤ r, ∃ r' ≤ q'', ∃ t : (sys P).Name,
    App r' T i t ∧ ∀ s ≤ r', ∃ s' ≤ s, ∃ Y : (sys P).Name, (sys P).SubsetF s' Y X ∧ J s' t Y ∧ HomF s' F Y k i

/-- The lemmas that unfold the logical symbols. -/
macro "unfold_forces" : tactic => `(tactic| simp only [SymmetricSystem.Forces, Formula.iff, Sent.bAll, Sent.bEx,
    (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular, (sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    (sys P).atomic.forceFormula_neg (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem, ForcingQuotient.AtomicData.forceFormula_equal])

theorem inj_iff {n} (v : Fin n → (sys P).Name) (p : P) (f a b : Fin n) :
    (sys P).Forces v p (SetLanguage.injection f a b) ↔ Inj p (v f) (v a) (v b) := by
  unfold Inj
  rw [forces_injection, forces_injection]
  rfl

theorem forces_two {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) : (sys P).Forces v p (two a) ↔ TwoF p (v a) := by
  unfold two
  unfold_forces
  rfl

theorem forces_isPow {n} (v : Fin n → (sys P).Name) (p : P) (a L : Fin n) : (sys P).Forces v p (isPow a L) ↔ PowF p (v a) (v L) := by
  unfold isPow
  unfold_forces
  simp only [(sys P).forces_subset]
  rfl

theorem forces_size {n} (v : Fin n → (sys P).Name) (p : P) (k s : Fin n) : (sys P).Forces v p (size k s) ↔ SizeF p (v k) (v s) := by
  unfold size
  unfold_forces
  simp only [inj_iff, Tk.forces_edge]
  rfl

theorem forces_injects {n} (v : Fin n → (sys P).Name) (p : P) (a b : Fin n) : (sys P).Forces v p (Sent.injects a b) ↔ InjsF p (v a) (v b) :=
  forces_injects_iff v p a b

theorem forces_injects1 {n} (v : Fin n → (sys P).Name) (p : P) (a b : Fin n) : (sys P).Forces v p (injects1 a b) ↔ Injs1F p (v a) (v b) := by
  unfold injects1
  unfold_forces
  simp only [inj_iff, Tk.forces_edge]
  rfl

theorem forces_colouring {n} (v : Fin n → (sys P).Name) (p : P) (F X k Γ : Fin n) :
    (sys P).Forces v p (colouring F X k Γ) ↔ ColF p (v F) (v X) (v k) (v Γ) := by
  unfold colouring
  unfold_forces
  simp only [(sys P).forces_subset, forces_size, Tk.forces_edge]
  rfl

theorem forces_homog {n} (v : Fin n → (sys P).Name) (p : P) (F Y k i : Fin n) : (sys P).Forces v p (homog F Y k i) ↔ HomF p (v F) (v Y) (v k) (v i) := by
  unfold homog
  unfold_forces
  simp only [(sys P).forces_subset, forces_size, Tk.forces_edge]
  rfl

theorem forces_arrow {n} (v : Fin n → (sys P).Name) (p : P) (X k Γ T : Fin n) :
    (sys P).Forces v p (arrow X k Γ T) ↔ ArrF InjsF p (v X) (v k) (v Γ) (v T) := by
  unfold arrow
  unfold_forces
  simp only [(sys P).forces_subset, forces_colouring, forces_homog, forces_injects, Tk.forces_edge]
  rfl

theorem forces_arrow1 {n} (v : Fin n → (sys P).Name) (p : P) (X k Γ T : Fin n) :
    (sys P).Forces v p (arrow1 X k Γ T) ↔ ArrF Injs1F p (v X) (v k) (v Γ) (v T) := by
  unfold arrow1
  unfold_forces
  simp only [(sys P).forces_subset, forces_colouring, forces_homog, forces_injects1, Tk.forces_edge]
  rfl

/-- What has to be shown in order to refute `Q` in the extension: a set `L`, a set `Γ`, a function `T` with the domain `Γ`, a number `r`, and the power set of `L`. -/
theorem forces_neg_Q {p : P} {r r' L Γ T Pw : (sys P).Name} (hr : (sys P).atomic.MemF p r omegaN) (hr2 : TwoF p r) (hr' : SuccF p r' r)
    (hL : InjsF p omegaN L) (hΓ : TwoF p Γ) (hT : FunF p T Γ) (hT' : ∀ i t : (sys P).Name, ∀ q ≤ p, App q T i t → InjsF q r' t)
    (hPw : PowF p Pw L) (h1 : ArrF Injs1F p Pw r' Γ T) (h2 : ∀ q ≤ p, ¬ ArrF InjsF q L r Γ T) : (sys P).Forces Fin.elim0 p Q.neg := by
  unfold Q
  unfold_forces
  intro q hq h
  have hm : ∀ {n} {v : Fin n → (sys P).Name} {φ : Formula n}, (sys P).Forces v p φ → (sys P).Forces v q φ := fun h => (sys P).atomic.forceFormula_mono hq h
  refine h2 q hq ((forces_arrow _ _ _ _ _ _).1 (h omegaN q le_rfl ((forces_isOmega_iff _ _ _).mpr ((sys P).atomic.eq_refl _ _))
    r q le_rfl ((sys P).atomic.mem_mono hq hr) q le_rfl (hm ((forces_two _ _ _).2 hr2)) r' q le_rfl (hm ((forces_successor _ _ _ _).2 hr'))
    L q le_rfl (hm ((forces_injects _ _ _ _).2 hL)) Γ q le_rfl (hm ((forces_two _ _ _).2 hΓ)) T q le_rfl (hm ((forces_functionOn_iff _ _ _ _).2 hT))
    q le_rfl ?_ Pw q le_rfl (hm ((forces_isPow _ _ _ _).2 hPw)) q le_rfl (hm ((forces_arrow1 _ _ _ _ _ _).2 h1))))
  intro i t q' hq' h3
  exact (forces_injects _ _ _ _).2 (hT' i t q' (hq'.trans hq) ((Tk.forces_edge _ _ _ _ _).1 h3))

end
end Erdos1167.FO
