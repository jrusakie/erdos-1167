import Puente.GCH
import FirstOrder.Controls

/-!
Standard finite exponents in any externally well-founded membership
structure. The hypothesis StableOmega is weaker than well-foundedness:
only the presentation of omega is requested. It is not assumed for the
arbitrary countable models used in the forcing argument.
-/
namespace Puente
noncomputable section

def numeral (M : Type) [SetModel M] : ℕ → Om M
  | 0 => Om.zero
  | n+1 => Om.succ (numeral M n)

class StableOmega (M : Type) [SetModel M] : Prop where
  onto : Function.Surjective (numeral M)

variable {M : Type} [SetModel M]

theorem stable_of_wf (w : WellFounded (SetModel.E (M := M))) : StableOmega M := by
  refine ⟨fun n => ?_⟩
  have hw : WellFounded (fun a b : Om M => a < b) := InvImage.wf Subtype.val w
  refine hw.induction (C := fun k => ∃ j, numeral M j = k) n ?_
  intro k ih
  rcases Om.cases k with rfl|⟨j,rfl⟩
  · exact ⟨0,rfl⟩
  obtain ⟨r,hr⟩ := ih j (Om.lt_succ_self j)
  exact ⟨r+1,congrArg Om.succ hr⟩

theorem numeral_mono (M : Type) [SetModel M] : StrictMono (numeral M) :=
  strictMono_nat_of_lt_succ fun i => Om.lt_succ_self (numeral M i)

theorem numeral_lt {i j : ℕ} : numeral M i < numeral M j ↔ i < j := (numeral_mono M).lt_iff_lt

theorem numeral_mem {n : ℕ} {a : M} :
    a ε (numeral M n).val ↔ ∃ i < n, a = (numeral M i).val := by
  induction n with
  | zero =>
    exact ⟨fun h => (not_mem_emp a h).elim,fun ⟨_,h,_⟩ => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    change a ε suc (numeral M n).val ↔ _
    rw [mem_suc,ih]
    constructor
    · rintro (⟨i,h,e⟩|h)
      · exact ⟨i,Nat.lt_succ_of_lt h,e⟩
      · exact ⟨n,Nat.lt_succ_self _,h⟩
    · rintro ⟨i,h,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
      · exact Or.inl ⟨i,hi,e⟩
      · exact Or.inr e

def standardFin (M : Type) [SetModel M] (n : ℕ) :
    Fin n ≃ El (numeral M n).val := Equiv.ofBijective
  (fun i : Fin n => (⟨(numeral M i.val).val,numeral_mem.mpr ⟨i,i.isLt,rfl⟩⟩ : El _))
  ⟨fun i j e => Fin.ext ((numeral_mono M).injective (Subtype.ext (congrArg (fun t : El (numeral M n).val => t.val) e))),
    fun a => by
      obtain ⟨i,h,e⟩ := numeral_mem.mp a.property
      exact ⟨⟨i,h⟩,Subtype.ext e.symm⟩⟩

open Erdos1167.FO.Controls in
theorem numeral_two {n : ℕ} :
    Two (SetModel.E (M := M)) (numeral M n).val ↔ 2 ≤ n := by
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩
    obtain ⟨i,hi,rfl⟩ := numeral_mem.mp hx
    obtain ⟨j,hj,rfl⟩ := numeral_mem.mp hy
    have hij : i ≠ j := fun e => ne (by rw [e])
    omega
  · intro hn
    exact ⟨_,numeral_mem.mpr ⟨0,by omega,rfl⟩,_,numeral_mem.mpr ⟨1,by omega,rfl⟩,
      fun h => Nat.zero_ne_one ((numeral_mono M).injective (Subtype.ext h))⟩

theorem initial_finite [StableOmega M] (n : Om M) : {k | k < n}.Finite := by
  obtain ⟨i,rfl⟩ := StableOmega.onto n
  refine ((Set.finite_Iio i).image (numeral M)).subset ?_
  intro k hk
  obtain ⟨j,rfl⟩ := StableOmega.onto k
  exact ⟨j,numeral_lt.mp hk,rfl⟩

variable {α β : Type} [Cod M α] [Cod M β]

theorem finite_df {s : Set α} (h : s.Finite) : Df M (fun x => x ∈ s) := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact Df.const False
  | @insert x s _ _ ih => exact (Df.id.eq (Df.const x)).or ih

theorem finite_map [Finite α] (f : α → β) : Df M f := by
  have h : Set.Finite {z : α × β | z.2 = f z.1} := by
    refine (Set.finite_range (fun x => (x,f x))).subset ?_
    exact fun z hz => ⟨z.1,Prod.ext rfl (Eq.symm hz)⟩
  exact Df.of_graph (finite_df h)

theorem Fnt.external [StableOmega M] {s : α → Prop} (h : Fnt M s) : {a | s a}.Finite := by
  obtain ⟨n,e,h⟩ := h
  exact ((initial_finite n).image e).subset fun x hx => h x hx

theorem Fnt.of_finite [Nonempty α] {s : Set α} (h : s.Finite) : Fnt M (fun a => a ∈ s) := by
  classical
  induction s,h using Set.Finite.induction_on with
  | empty => exact Fnt.empty
  | @insert a s _ _ ih =>
    obtain ⟨n,e,h⟩ := ih
    let d (k : Om M) := if k = n then a else e k
    refine ⟨Om.succ n,⟨d,by unfold d; fun_prop⟩,?_⟩
    rintro x (rfl|hs)
    · exact ⟨n,Om.lt_succ_self _,ite_eq_left rfl⟩
    · obtain ⟨k,hk,hx⟩ := h x hs
      exact ⟨k,Om.lt_succ.mpr hk.le,(ite_eq_right hk.ne).trans hx⟩

end
end Puente
