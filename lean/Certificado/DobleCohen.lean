import Certificado.Representantes
import Certificado.Cilindros

/-! Simultaneous solution of two lists of generic bit constraints. -/
namespace Puente.Cohen
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W J : Type} [SetModel M] [Cod M X] [Small M X] [Cod M W] [Small M W]
  [Cod M J] [Small M J] {k : Ic M} (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)]
  {R S : J → Prop} {Y : W → Prop} {F H : W → J → X} {A B : J → X}

def Fixed (G : GenericFilter (Cohen k X)) (Y : W → Prop) (R : J → Prop)
    (F : W → J → X) (A : J → X) :=
  ∀ j, R j → ∀ w, Y w → ∀ v, Y v → F w j = F v j → w ≠ v → bit G (F w j) = bit G (A j)

def Agree (G : GenericFilter (Cohen k X)) (Y : W → Prop) (R S : J → Prop)
    (F H : W → J → X) (A B : J → X) :=
  ∀ w, Y w → ∀ i, R i → ∀ j, S j → F w i = H w j → bit G (A i) = bit G (B j)

theorem both (a : k.Inacc) (dR : Df M R) (s : num M R < k) (dS : Df M S) (t : num M S < k)
    (dY : Df M Y) (l : k ≤ num M Y)
    (dF : Df M (fun z : W × J => F z.1 z.2)) (dA : Df M A)
    (dH : Df M (fun z : W × J => H z.1 z.2)) (dB : Df M B)
    (f : Fixed G Y R F A) (h : Fixed G Y S H B)
    (p : Agree G Y R R F F A A) (q : Agree G Y S S H H B B) (r : Agree G Y R S F H A B) :
    ∃ w, Y w ∧ (∀ j, R j → bit G (F w j) = bit G (A j)) ∧
      ∀ j, S j → bit G (H w j) = bit G (B j) := by
  classical
  let T (z : Prop × J) := if z.1 then R z.2 else S z.2
  let C (z : Prop × J) := if z.1 then A z.2 else B z.2
  let U (w : W) (z : Prop × J) := if z.1 then F w z.2 else H w z.2
  have sm : num M T < k := by
    have e := num_prod a (by fun_prop : Df M (fun _ : Prop => True)) (by fun_prop)
      (num_all.trans_lt (Prepare.props.trans_lt a.uncountable))
      (num_union a.uncountable dR dS s t)
    refine (num_mono (by unfold T; fun_prop) (by fun_prop) ?_).trans_lt e
    rintro ⟨i,j⟩ h
    exact ⟨trivial,by by_cases z : i <;> simp only [T,z,ite_true,ite_false] at h <;> first | exact Or.inl h | exact Or.inr h⟩
  have agree : Agree G Y T T U U C C := by
    rintro w y ⟨i,j⟩ u ⟨a,b⟩ v e
    by_cases x : i <;> by_cases z : a <;>
      simp only [U,T,C,x,z,ite_true,ite_false] at u v e ⊢
    · exact p w y j u b v e
    · exact r w y j u b v e
    · exact (r w y b v j u e.symm).symm
    exact q w y j u b v e
  have fixed : Fixed G Y T U C := by
    rintro ⟨i,j⟩ u w y v z e n
    by_cases x : i <;> simp only [U,T,C,x,ite_true,ite_false] at u e ⊢
    · exact f j u w y v z e n
    exact h j u w y v z e n
  obtain ⟨w,y,z⟩ := copy_bits G a (by unfold T; fun_prop) sm dY l (F := U)
    (by unfold U; fun_prop) (A := C) (by unfold C; fun_prop) agree fixed
  refine ⟨w,y,fun j u => ?_,fun j u => ?_⟩
  · simpa only [U,C,ite_true] using z (True,j) (by simpa only [T,ite_true] using u)
  simpa only [U,C,ite_false] using z (False,j) (by simpa only [T,ite_false] using u)

end
end Puente.Cohen
