import Fragmento.Axiomas
import Fragmento.Ordinal

/-!
Select the least cardinal satisfying the local hypothesis using
internal minimality, then cut down to a set in the given model.
No actual well-foundedness or standardness of that model is used.
-/
namespace Puente.Bounded.Slice
open Erdos1167.Certificate OAI.PartitionConsistency Formula
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {Y : M}
local notation "E" => (SetModel.E (M := M))

def eligible (K B : M) :=
  Ic.omega M < Ic.card K ∧ Ic.card K < Ic.card B ∧ StrongLimit (Ic.card B) ∧
  Supports (Ic.card K) (El B)

def candidate (k : Ic M) := ∃ K B, Ic.card K = k ∧ eligible K B

theorem eligible_iff (K B : M) :
    eligible K B ↔ Ic.omega M < Ic.card K ∧ Ic.card K < Ic.card B ∧
      Realize E ![K,B] ((Local.limitAt 1).conj (Local.oneMeasure 0 1)) := by
  simp only [eligible,Realize,Local.limit_iff,Local.one_iff,strong_iff,realize_support]
  rfl

@[fun_prop] theorem eligible_df {K B : A → M} (a : Df M K) (b : Df M B) :
    Df M (fun x => eligible (K x) (B x)) := by
  let φ : Formula 2 := (Local.limitAt 1).conj (Local.oneMeasure 0 1)
  have f : Df M (fun x => Realize E ![K x,B x] φ) := by
    refine (definable φ (v := fun x => ![K x,B x]) (w := fun _ _ => True) (by fun_prop) ?_).congrP
      (fun _ => global _ _)
    intro i
    fin_cases i
    · exact a
    · exact b
  exact (Df.and (by fun_prop : Df M (fun x => Ic.omega M < Ic.card (K x)))
    (Df.and (by fun_prop : Df M (fun x => Ic.card (K x) < Ic.card (B x))) f)).congrP
      fun _ => eligible_iff _ _

theorem first (h : Local.Holds E) :
    ∃ k b : Ic M, Bound k b ∧ ∀ i, candidate i → ¬ i < k := by
  have p : ∃ k : Ic M, candidate k := by
    obtain ⟨K,w,B,g,v,e,l,m⟩ := h
    rw [Reading.omega_iff] at g
    subst w
    exact ⟨_,K,B,rfl,below.mp v,below.mp e,strong_iff.mp l,realize_support.mpr m⟩
  have df : Df M (@candidate M _) := by unfold candidate; fun_prop
  obtain ⟨k,⟨K,B,rfl,a,l,u,v⟩,m⟩ := (IWO.wo (M := M) (α := Ic M)).min df p
  exact ⟨_,_,Bound.ofSupport a l u rfl v,m⟩

theorem Segment.no_local (s : Segment k Y) (m : ∀ i, candidate i → ¬ i < k) :
    Realize (rel Y) Fin.elim0 Local.Hyp.neg := by
  intro h
  obtain ⟨K,w,B,g,v,e,l,z⟩ := (Local.read _).mp h
  have t := s.below_in.mp v
  rw [s.omega_eq g] at t
  exact m _ ⟨K.val,B.val,rfl,t,s.below_in.mp e,s.strong l,s.closed.measured.mp z⟩
    (s.size K.property)

theorem truncate (h : Local.Holds E) (n : ℕ) :
    ∃ Y : M, Internal.ZFC (rel Y) ∧ Realize (rel Y) Fin.elim0 (Finite.Degree n) ∧
      Realize (rel Y) Fin.elim0 Local.Hyp.neg := by
  obtain ⟨k,b,u,m⟩ := first h
  obtain ⟨Y,hY⟩ := segment u.inacc
  obtain ⟨i,_,l,r⟩ := unbounded u n _ u.uncountable
  exact ⟨Y,hY.zfc,hY.finite l r,hY.no_local m⟩

end
end Puente.Bounded.Slice

