import Certificado.Conserva

/-! Transport on arbitrary internal support types and a two-power bound
for the uses of partial supercompactness. -/
namespace Puente
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P B X : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M X] [Small M X] {D : Filter A} {k : Ic M}

theorem Ultra.map (u : Ultra k D) {f : A → B} (d : Df M f) : Ultra k (Filter.map f D) := by
  let := u.ne
  refine ⟨inferInstance,?_,?_,?_⟩
  · exact u.eventually (p := fun p : Fn M B Prop => fun a => p (f a)) (by fun_prop)
  · intro p dp
    exact u.split _ (dp.comp d)
  · intro I _ _ l p dp h
    exact u.meet l (fun i a => p i (f a))
      (dp.comp (f := fun z : I × A => (z.1,f z.2)) (by fun_prop)) h

def Supports (k : Ic M) (X : Type) [Cod M X] [Small M X] :=
  ∃ D : Filter (Fn M X Prop), Normal k D (fun s b => s b)

theorem Normal.supports {s : A → X → Prop} (u : Normal k D s) : Supports k X := by
  let f : A → Fn M X Prop := fun a => ⟨s a,u.ds.sec a⟩
  have d : Df M f := Df.lam u.ds _
  refine ⟨Filter.map f D,u.map d,by fun_prop,u.small,u.fine,?_⟩
  intro p dp g
  exact u.diag (fun b a => p b (f a))
    (dp.comp (f := fun z : X × A => (z.1,f z.2)) (by fun_prop)) g

theorem Supports.mono (h : Supports k X) (m : Ic.mk M B ≤ Ic.mk M X) : Supports k B := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,d,i⟩ := Ic.mk_le.mp m
  exact (u.restrict d i).supports

def PartialSC (k r : Ic M) :=
  Ic.omega M < k ∧ ∀ X : Type, ∀ [Cod M X] [Small M X], Ic.mk M X ≤ r → Supports k X

theorem Supports.inacc (u : Supports k k.V) (hi : Ic.omega M < k) : k.Inacc := by
  obtain ⟨D,s⟩ := u
  obtain ⟨_,df,_,tail⟩ := s.seed hi.le
  exact s.inacc hi df tail

theorem PartialSC.inacc {r : Ic M} (h : PartialSC k r) (g : k ≤ r) : k.Inacc :=
  (h.2 k.V ((Ic.mk_V _).trans_le g)).inacc h.1

variable [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
  (G : GenericFilter P) [hG : Fact (Gen M G)]

theorem pow_up (X : Type) [Cod M X] [Small M X] :
    (Ic.mk (Ext M G) (Ck M G X)).exp ≤
      Ic.mk (Ext M G) (Ck M G (Fn M (X × P) Prop)) := by
  rw [Ic.exp_mk,Ic.mk_le]
  let Cont := Ck M G (Fn M (X × P) Prop)
  let rel (T : Cont) (x : Ck M G X) := ∃ p, Gm G p ∧ (dn T) (dn x,p)
  have d : Df (Ext M G) (fun z : Cont × Ck M G X => rel z.1 z.2) :=
    Df.gen₂ (S := fun (T : Fn M (X × P) Prop) x p => T (x,p)) (by fun_prop)
  let σ : Cont → Fn (Ext M G) (Ck M G X) Prop := fun T => ⟨rel T,d.sec T⟩
  refine Emb.of_surj (g := σ) (Df.lam d _) fun f => ?_
  obtain ⟨T,_,e⟩ := exists_name f.df
  exact ⟨up T,Fn.ext' fun x => propext (e (dn x)).symm⟩

theorem lift_le (h : Ic.mk M A ≤ Ic.mk M B) :
    Ic.mk (Ext M G) (Ck M G A) ≤ Ic.mk (Ext M G) (Ck M G B) :=
  Ic.mk_le.mpr ((Ic.mk_le.mp h).lift)

theorem tower_up (k : Ic M) (hi : Ic.omega M ≤ k) {n : ℕ} (size : Ic.mk M P ≤ k.tower n)
    (j : ℕ) :
    (target G k).tower j ≤ Ic.mk (Ext M G) (Ck M G (k.tower (n+j)).V) := by
  induction j with
  | zero =>
    rw [Ic.tower_zero]
    apply lift_le
    rw [Ic.mk_V,Ic.mk_V]
    exact k.tower_ge _
  | succ j ih =>
    rw [Ic.tower_succ]
    refine (Ic.exp_mono ih).trans ((pow_up G _).trans (lift_le G ?_))
    rw [Ic.mk_V]
    exact Ic.tower_fn hi (Ic.pair_le (Ic.tower_hi hi (n+j)) (Ic.mk_V _).le
      (size.trans (k.tower_mono (Nat.le_add_right n j)))) (Prepare.props.trans (Ic.tower_hi hi _))

end
end Puente
