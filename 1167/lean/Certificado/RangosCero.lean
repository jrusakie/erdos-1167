import Certificado.ColumnasVivas

/-! Erdős–Rado on pairs of ranks. This is the only use of the
strict gap between the continuum and the cofinality in this step. -/
namespace Puente.Mag.Levels
open Sequence
noncomputable section
variable {M : Type} [SetModel M] {χ : Ic M}

def Zeros (A : Matrix χ) (b i : χ.V) :=
  (A b).1 i = Om.zero ∧ (A b).2 i = Om.zero

def Triangle (A : Matrix χ) (b i j : χ.V) :=
  (A b).1 i = (A b).1 j ∧ (A b).1 i = (A i).1 j ∧
  (A b).2 i = (A b).2 j ∧ (A b).2 i = (A i).2 j

theorem zeros_frequent (r : χ.Regular) (g : (Ic.omega M).exp < χ)
    (A : Matrix χ) (l : χ.V)
    (h : ∀ b i j, l < b → b < i → i < j → Triangle A b i j → Zeros A b i) :
    ∃ b, l < b ∧ ∀ i, ∃ j, i < j ∧ Zeros A b j := by
  by_contra v
  have a : ∀ b, ∃ i, l < b → ∀ j, i < j → ¬Zeros A b j := by
    intro b
    by_cases m : l < b
    · have h : ¬∀ i, ∃ j, i < j ∧ Zeros A b j := fun e => v ⟨b,m,e⟩
      obtain ⟨i,u⟩ := not_forall.mp h
      exact ⟨i,fun _ j q z => u ⟨j,q,z⟩⟩
    exact ⟨l,fun f => (m f).elim⟩
  obtain ⟨f,df,u⟩ := choice (M := M)
    (R := fun b i => l < b → ∀ j, i < j → ¬Zeros A b j) (by unfold Zeros; fun_prop) a
  obtain ⟨m,lm⟩ := Ic.later ((Ic.lt_exp _).trans g) l
  obtain ⟨p,dp,w,z,q⟩ := Ic.spaced r.inf (fun i : χ.V => (Ic.V_lt i).trans_eq r.eq.symm)
    (Df.const m) df
  let F (i j : χ.V) := ((A (p i)).1 (p j),(A (p i)).2 (p j))
  have s : Ic.mk M (Om M) ≤ Ic.omega M := (Ic.mk_el _).le
  obtain ⟨e,x,_,t,b⟩ := ER.pairs (v := Ic.omega M) le_rfl (Ic.pair_le le_rfl s s)
    (g.trans_eq (Ic.mk_V _).symm) (f := F) (by unfold F; fun_prop)
  have f0 := Ic.lt_succ (Ic.omega M)
  obtain ⟨i⟩ := (Ic.omega M).succ.V_pos f0.le
  obtain ⟨j,ij⟩ := Ic.later f0 i
  obtain ⟨k,jk⟩ := Ic.later f0 j
  have a1 := (b i j ij).trans (b i k (ij.trans jk)).symm
  have a2 := (b i j ij).trans (b j k jk).symm
  have a3 := lm.trans_le (z (e i))
  refine u _ a3 (p (e j)) (q _ _ (t ij)) (h _ _ _ a3 (w (t ij)) (w (t jk)) ?_)
  exact ⟨congrArg Prod.fst a1,congrArg Prod.fst a2,congrArg Prod.snd a1,congrArg Prod.snd a2⟩

end
end Puente.Mag.Levels
