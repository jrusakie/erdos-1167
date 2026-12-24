import Fragmento.Escala
import Fragmento.Minimo

/-!
A separation entirely in finite degrees. The least eligible cardinal
is selected internally. Choosing a least element for the external
membership relation would be unjustified in general.
-/
namespace Puente.Bounded.Slice
open Erdos1167.Certificate OAI.PartitionConsistency Formula
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {n : ℕ} {Y : M}
local notation "E" => (SetModel.E (M := M))

theorem degree_df (n : ℕ) : Df M (fun i : Ic M => PartialSC i (i.tower n)) := by
  let f (i : Ic M) := (![i.set,i.set] : Fin 2 → M)
  have d : Df M (fun i => Realize E (f i) (Finite.layers n)) := by
    refine (definable (Finite.layers n) (v := f) (w := fun _ _ => True) (by fun_prop) ?_).congrP
      (fun _ => global _ _)
    intro i
    fin_cases i <;> change Df M (fun j : Ic M => j.set) <;> fun_prop
  refine (Df.and (by fun_prop : Df M (fun i : Ic M => Ic.omega M < i)) d).congrP fun i => ?_
  have h : Realize E (f i) (Finite.layers n) ↔
      Supports (Ic.card i.set) (El (Prepare.coords n i.set)) := Finite.internalLayers _ _
  rw [h]
  exact ⟨fun v => ⟨v.1,(degree_iff _ v.1 n).mp v⟩,fun v => (degree_iff i v.1 n).mpr v.2⟩

theorem Segment.finite_up (s : Segment k Y) (v : Realize (rel Y) Fin.elim0 (Finite.Degree n)) :
    ∃ i : Ic M, i < k ∧ PartialSC i (i.tower n) := by
  simp only [Finite.Degree,Realize,Formula.neg,Erdos1167.FO.Controls.realize_isOmega,
    Erdos1167.FO.Controls.realize_injects,realize_rename] at v
  obtain ⟨K,w,h,q,L⟩ := v
  simp only [Fin.snoc, Fin.castLT] at h q
  have t := s.below_in.mp q
  rw [s.omega_eq h] at t
  have eq : (Fin.snoc (Fin.snoc Fin.elim0 K) w : Fin 2 → El Y) ∘
      (![0,0] : Fin 2 → Fin 2) = ![K,K] := by funext j; fin_cases j <;> rfl
  rw [eq,interpret] at L
  have f : Subtype.val ∘ (![K,K] : Fin 2 → El Y) = ![K.val,K.val] := by
    funext j; fin_cases j <;> rfl
  rw [f] at L
  have y := (s.closed.layer K n).mp L
  refine ⟨_,s.size K.property,t,fun B _ _ g => y.mono ?_⟩
  rwa [Ic.mk_el,Finite.size]

theorem cut_degree (h : ∃ k : Ic M, PartialSC k (k.tower (n+3))) :
    ∃ Y : M, Internal.ZFC (rel Y) ∧ Realize (rel Y) Fin.elim0 (Finite.Degree n) ∧
      Realize (rel Y) Fin.elim0 (Finite.Degree (n+3)).neg := by
  obtain ⟨k,v,m⟩ := (IWO.wo (M := M) (α := Ic M)).min (degree_df (n+3)) h
  obtain ⟨X,s⟩ := segment (v.inacc (k.tower_ge _))
  obtain ⟨i,_,l,r⟩ := smaller v _ v.1
  refine ⟨X,s.zfc,s.finite l r,fun u => ?_⟩
  obtain ⟨j,b,p⟩ := s.finite_up u
  exact m j p b

end
end Puente.Bounded.Slice

