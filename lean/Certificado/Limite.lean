import Certificado.Altura

/-!
The internal beth-omega of the extension is bounded by the cardinality
of a checked set. The induction parameter here is a natural of the
extension. No identification of nonstandard natural numbers is needed.
-/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P : Type} [SetModel M] [Cod M A] [Small M A] [Cod M P] [Small M P]
  [Preorder P] [DfOrder M P] (G : GenericFilter P) [Fact (Gen M G)] {k : Ic M}

theorem target_mono {a b : Ic M} (h : a ≤ b) : target G a ≤ target G b :=
  lift_le G ((Ic.mk_V _).trans_le (h.trans_eq (Ic.mk_V _).symm))

theorem target_sub (x y : M) (l : incl y x) :
    target G (Ic.card y) =
      num (Ext M G) (fun z : Ck M G (El x) => (dn z).val ε y) := by
  let f : El y → El x := fun z => ⟨z.val,l _ z.property⟩
  have d : Df M f := by unfold f; fun_prop
  have q : Df M (fun z : El x => z.val ε y) := by fun_prop
  have a : compr (M := M) (fun z : El x => z.val ε y) = y := by
    refine set_ext fun w => ?_
    rw [mem_compr q]
    exact ⟨fun ⟨_,e,g⟩ => e.symm ▸ g,fun h => ⟨⟨w,l _ h⟩,rfl,h⟩⟩
  apply le_antisymm
  · have t := num_inj (M := Ext M G) (p := fun _ : Ck M G (El y) => True)
      (by fun_prop) (q' := fun z : Ck M G (El x) => (dn z).val ε y) (Df.pred q)
      (Df.lift d) (fun z _ => (dn z).property) fun z _ w _ e =>
        Ck.ext (Subtype.ext (congrArg (fun z : Ck M G (El x) => (dn z).val) e))
    rw [num_all] at t
    exact (lift_le G ((Ic.mk_V _).trans_le (Ic.mk_el _).symm.le)).trans t
  · refine (num_lift G q).trans (lift_le G ?_)
    rw [Ic.mk_el,a,Ic.mk_V]

theorem target_stage (k : Ic M) :
    Df (Ext M G) (fun i : Ck M G (Om M) => target G (k.stage (dn i))) := by
  let R (i : Om M) (x : El k.heap) := x.val ε k.stack i
  have d := Df.rel₂ (G := G) (S := R) (by unfold R; fun_prop)
  exact (Df.num (p := fun i z => R (dn i) (dn z)) d).congr fun i =>
    target_sub G k.heap (k.stack (dn i)) (k.stack_sub _)

theorem target_exp {l : Ic M} (hi : Ic.omega M ≤ l) (s : Ic.mk M P ≤ l) :
    (target G l).exp ≤ target G l.exp := by
  refine (pow_up G l.V).trans (lift_le G ?_)
  rw [Ic.mk_V,← Ic.exp_mk]
  exact Ic.exp_mono (Ic.pair_le hi (Ic.mk_V _).le s)

theorem target_beth (hi : Ic.omega M ≤ k) {m : ℕ} (size : Ic.mk M P ≤ k.tower m) :
    (target G k).beth ≤ target G k.beth := by
  obtain ⟨i,e⟩ := k.tower_stage m
  have d := target_stage G k
  let R (n : Om (Ext M G)) (j : Ck M G (Om M)) :=
    (target G k).stage n ≤ target G (k.stage (dn j)) ∧ k.tower m ≤ k.stage (dn j)
  have f : Df (Ext M G) (fun j : Ck M G (Om M) => k.tower m ≤ k.stage (dn j)) :=
    Df.pred (S := fun j : Om M => k.tower m ≤ k.stage j) (by fun_prop)
  have df : Df (Ext M G) (fun n => ∃ j, R n j) := by
    unfold R
    apply Df.ex
    exact Df.and (Df.icLe (by fun_prop) (d.comp Df.snd')) (f.comp Df.snd')
  have u : ∀ n, ∃ j, R n j := by
    refine Om.ind df ⟨up i,?_,e.le⟩ ?_
    · rw [Ic.stage_zero]
      exact target_mono G ((k.tower_ge m).trans_eq e)
    · rintro n ⟨j,l,w⟩
      refine ⟨up (Om.succ (dn j)),?_⟩
      change (target G k).stage (Om.succ n) ≤ target G (k.stage (Om.succ (dn j))) ∧
        k.tower m ≤ k.stage (Om.succ (dn j))
      rw [Ic.stage_succ,Ic.stage_succ]
      exact ⟨(Ic.exp_mono l).trans (target_exp G ((Ic.tower_hi hi m).trans w) (size.trans w)),
        w.trans (Ic.lt_exp _).le⟩
  refine Ic.beth_le _ ((om_eq G).symm.trans_le (lift_le G ?_)) fun n => ?_
  · rw [Ic.mk_el,Ic.mk_V]
    exact hi.trans k.lt_beth.le
  · obtain ⟨j,v,_⟩ := u n
    exact v.trans (target_mono G (k.stage_le _))

theorem target_long (hi : Ic.omega M ≤ k) {m : ℕ} (size : Ic.mk M P ≤ k.tower m)
    (j : ℕ) : (target G k).beth.tower j ≤ target G (k.beth.tower j) := by
  induction j with
  | zero =>
    rw [Ic.tower_zero,Ic.tower_zero]
    exact target_beth G hi size
  | succ j ih =>
    rw [Ic.tower_succ,Ic.tower_succ]
    exact (Ic.exp_mono ih).trans (target_exp G (Ic.tower_hi (hi.trans k.lt_beth.le) j)
      ((size.trans (k.tower_lt m).le).trans (k.beth.tower_ge j)))

end
end Puente
