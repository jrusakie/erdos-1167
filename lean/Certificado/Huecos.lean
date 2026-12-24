import Certificado.Indices
import Certificado.Subconjuntos

/-! Freeing a countable supply of colours without lowering targets.
The selection of the least remaining target is internal. It does not
use an external countable subset or an external infinite permutation. -/
namespace Puente
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [StableOmega M] [Cod M Γ] [Small M Γ]

theorem df_double (M : Type) [SetModel M] [StableOmega M] : Df M (fun n : ℕ => 2*n) := by
  obtain ⟨g,dg,h0,hs⟩ := Om.rec_ex' (M := M) (0 : ℕ) (F := fun _ n => n+1+1) (by fun_prop)
  refine (dg.comp (f := numeral M) (by fun_prop)).congr ?_
  intro n
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    rw [numeral,hs,← ih]
    omega

namespace Partition

theorem increasing_colours (k : Γ → Ic M) (dk : Df M k) (U : Γ → Prop)
    (du : Df M U) (hu : {a | U a}.Infinite) :
    ∃ e : ℕ → Γ, Df M e ∧ Function.Injective e ∧ (∀ i, U (e i)) ∧ Monotone (fun i => k (e i)) := by
  classical
  let fresh (n : ℕ) (g : Fn M ℕ Γ) (y : Γ) := U y ∧ ∀ m, m < n → g m ≠ y
  have ex (n : ℕ) (g : Fn M ℕ Γ) : ∃ a, fresh n g a := by
    by_contra hn
    refine hu ((Set.finite_Iio n).image g |>.subset ?_)
    intro x hx
    by_contra h
    exact hn ⟨x,hx,fun m hm e => h ⟨m,hm,e⟩⟩
  let best (n : ℕ) (g : Fn M ℕ Γ) (a : Γ) := fresh n g a ∧ ∀ b, fresh n g b → k a ≤ k b
  have good (z : ℕ × Fn M ℕ Γ) : ∃ a, best z.1 z.2 a := by
    obtain ⟨a,ha⟩ := ex z.1 z.2
    obtain ⟨_,⟨b,hb,rfl⟩,h⟩ := IWO.min (M := M)
      (p := fun c : Ic M => ∃ a, fresh z.1 z.2 a ∧ k a = c) (by simp only [fresh,ne_eq]; fun_prop) ⟨_,a,ha,rfl⟩
    exact ⟨b,hb,fun y hy => h _ ⟨_,hy,rfl⟩⟩
  obtain ⟨H,dH,eH⟩ := choice (M := M) (R := fun (z : ℕ × Fn M ℕ Γ) a => best z.1 z.2 a)
    (by simp only [best,fresh,ne_eq]; fun_prop) good
  obtain ⟨a,_⟩ := hu.nonempty
  obtain ⟨e,de,he⟩ := (IWO.wo (M := M) (α := ℕ)).rec_ex a
    (H := fun n g => H (n,g)) (by fun_prop)
  have spec (n : ℕ) : U (e n) ∧ (∀ m, m < n → e m ≠ e n) ∧
      ∀ b, U b → (∀ m, m < n → e m ≠ b) → k (e n) ≤ k b := by
    obtain ⟨d,w⟩ := he n
    have h := eH (n,⟨cut (· < ·) a n e,d⟩)
    rw [w]
    refine ⟨h.1.1,fun m hm => ?_,fun b hb q => h.2 b ⟨hb,fun m hm => ?_⟩⟩
    · have h' := h.1.2 m hm
      change cut (· < ·) a n e m ≠ _ at h'
      rwa [show cut (· < ·) a n e m = e m by simp [cut,hm]] at h'
    · change cut (· < ·) a n e m ≠ b
      simpa [cut,hm] using q m hm
  refine ⟨e,de,fun i j eq => ?_,fun i => (spec i).1,fun i j l => ?_⟩
  · rcases lt_trichotomy i j with l|l|l
    · exact ((spec j).2.1 i l eq).elim
    · exact l
    · exact ((spec i).2.1 j l eq.symm).elim
  · exact (spec i).2.2 _ (spec j).1 fun m hm => (spec j).2.1 m (hm.trans_le l)

theorem reserve (k : Γ → Ic M) (dk : Df M k) (U : Γ → Prop)
    (du : Df M U) (hu : {a | U a}.Infinite) :
    ∃ (j : Γ → Γ) (b : ℕ → Γ), Df M j ∧ Function.Injective j ∧ (∀ a, k a ≤ k (j a)) ∧
      Df M b ∧ Function.Injective b ∧ (∀ n, U (b n)) ∧ (∀ n a, b n ≠ j a) ∧
      (∀ a, ¬ U a → j a = a) := by
  obtain ⟨e,de,inj,mem,mono⟩ := increasing_colours k dk U du hu
  have dd := df_double M
  let R (x y : Γ) := (∃ n, x = e n ∧ y = e (2*n+1)) ∨ ((∀ n, x ≠ e n) ∧ y = x)
  obtain ⟨j,dj,hj⟩ := choice (M := M) (R := R)
    (by simp only [R,ne_eq]; fun_prop) fun a => by
      by_cases h : ∃ n, a = e n
      · obtain ⟨n,rfl⟩ := h
        exact ⟨_,.inl ⟨n,rfl,rfl⟩⟩
      · exact ⟨_,.inr ⟨not_exists.mp h,rfl⟩⟩
  refine ⟨j,fun n => e (2*n),dj,fun x y eq => ?_,fun x => ?_,by fun_prop,
    fun x y h => by have := inj h; omega,fun n => mem _,fun n x h => ?_,fun x hx => ?_⟩
  · rcases hj x with ⟨n,ex,hx⟩|⟨nx,hx⟩ <;> rcases hj y with ⟨m,ey,hy⟩|⟨ny,hy⟩
    · have := inj (hx.symm.trans (eq.trans hy))
      exact ex.trans ((congrArg e (by omega : n = m)).trans ey.symm)
    · exact (ny _ (hy.symm.trans (eq.symm.trans hx))).elim
    · exact (nx _ (hx.symm.trans (eq.trans hy))).elim
    · exact hx.symm.trans (eq.trans hy)
  · rcases hj x with ⟨n,ex,hx⟩|⟨_,hx⟩
    · rw [hx,ex]
      exact mono (by omega : n ≤ 2*n+1)
    · exact le_of_eq (congrArg k hx.symm)
  · rcases hj x with ⟨m,_,hx⟩|⟨nx,hx⟩
    · have := inj (h.trans hx)
      omega
    · exact nx _ (hx.symm.trans h.symm)
  · rcases hj x with ⟨n,rfl,_⟩|⟨_,e⟩
    · exact (hx (mem _)).elim
    · exact e

end Partition
end
end Puente
