import Fragmento.Singular

/-!
Preserving the singular witness needs no general preservation theorem.
No new maps of length at most μ, and no folding at the critical cardinal,
suffice. Both are statements about internal maps in actual extensions.
-/
namespace Puente.Bounded
open Checked OAI.PartitionConsistency.ForcingQuotient Tables
noncomputable section
variable {M I P : Type} [SetModel M] [Cod M I] [Small M I] [Cod M P] [Small M P]
  [Preorder P] [DfOrder M P] {k μ : Ic M}

def Old (G : GenericFilter P) [Fact (Gen M G)] (μ : Ic M) :=
  ∀ (I S : Type) [Cod M I] [Small M I] [Cod M S] [Small M S], Ic.mk M I ≤ μ →
    ∀ F : New M G I S, Df M (fun i => dn (F (up i)))

variable {G : GenericFilter P} [Fact (Gen M G)]

theorem Old.nf (h : Old G μ) : NoFold G μ := by
  intro B _ _ l
  have sm := l.trans_eq (Ic.mk_V _).symm
  apply Ic.mk_lt.mpr
  rintro ⟨F,dF,j⟩
  have v := h μ.V B (Ic.mk_V _).le ⟨F,dF⟩
  exact Ic.mk_lt.mp sm ⟨_,v,fun _ _ e => congrArg dn (j (Ck.ext e))⟩

theorem Old.predicate (h : Old G μ) (le : Ic.mk M I ≤ μ) {p : Ck M G I → Prop}
    (d : Df (Ext M G) p) : Df M (fun x => p (up x)) := by
  classical
  let F (i : Ck M G I) : Ck M G Prop := if p i then up True else up False
  have df : Df (Ext M G) F := by unfold F; fun_prop
  have g := h I Prop le ⟨F,df⟩
  exact g.congrP (fun x => by change p (up x) ↔ dn (F (up x)); simp [F,apply_ite dn])

/-- The properties of the ground predicates that suffice to
transfer a singular strong limit and its local power equation. -/
structure Retains (G : GenericFilter P) [Fact (Gen M G)] (μ : Ic M) : Prop where
  nf : NoFold G μ
  predicate : ∀ {I : Type} [Cod M I] [Small M I], Ic.mk M I ≤ μ →
    ∀ {p : Ck M G I → Prop}, Df (Ext M G) p → Df M (fun x => p (up x))

theorem Old.retains (h : Old G μ) : Retains G μ := ⟨h.nf,fun l => h.predicate l⟩

theorem Retains.power (h : Retains G μ) (l : Ic.mk M I ≤ μ) :
    (Ic.mk (Ext M G) (Ck M G I)).exp ≤ Ic.mk (Ext M G) (Ck M G (Fn M I Prop)) := by
  let F (X : Ck M G (Fn M I Prop)) : Fn (Ext M G) (Ck M G I) Prop :=
    ⟨fun a => dn X (dn a),Df.pred (dn X).df⟩
  have d : Df (Ext M G) F := Df.lam (Df.rel₂ (S := fun (X : Fn M I Prop) a => X a)
    (by fun_prop)) (fun X => (F X).df)
  rw [Ic.exp_mk,Ic.mk_le]
  exact Emb.of_surj d fun X => ⟨up ⟨_,h.predicate l X.df⟩,Fn.ext' fun _ => rfl⟩

theorem succUp [Countable M] (G : GenericFilter P) [Fact (Gen M G)]
    (hi : Ic.omega M ≤ μ) : target G μ.succ ≤ (target G μ).succ := by
  by_contra! e
  obtain ⟨b,w⟩ := cover_any (hi.trans (Ic.lt_succ _).le) ((Ic.mk_V _).trans_lt e)
  have size := Ic.lt_succ_iff.mp (Ic.below_lt b)
  exact (Ic.lt_succ (target G μ)).not_ge ((Ic.mk_V _).symm.trans_le
    ((Ic.mk_le.mpr w).trans (lift_le G (size.trans_eq (Ic.mk_V _).symm))))

theorem Retains.cofinality (h : Retains G μ) (hi : Ic.omega M < μ) (cf : μ.cf = Ic.omega M) :
    (target G μ).cf = Ic.omega (Ext M G) := by
  obtain ⟨f,df,hf⟩ := Ic.cofinal_map hi.le
  obtain ⟨g,dg,n,s⟩ := Checked.ord_iso h.nf
  let t (i : Ck M G μ.cf.V) := g (up (f (dn i)))
  have dt : Df (Ext M G) t := dg.comp (df.lift (G := G))
  let p (x : (target G μ).V) := ∃ i, t i = x
  have d : Df (Ext M G) p := by unfold p; fun_prop
  have u : Cof p := by
    intro x
    obtain ⟨y,rfl⟩ := s x
    obtain ⟨i,l⟩ := hf (dn y)
    exact ⟨_,⟨up i,rfl⟩,n.monotone (show y ≤ up (f i) from l)⟩
  refine le_antisymm ((Ic.cf_le_num d u).trans ((num_range (p := fun _ => True)
    (by fun_prop) d dt (fun _ ⟨i,v⟩ => ⟨i,trivial,v⟩)).trans
      (num_all.trans_le ?_))) (Ic.cf_ge_omega (h.nf.upper hi))
  rw [← om_eq G]
  exact lift_le G ((Ic.mk_V _).trans_le (cf.trans (Ic.mk_el _).symm).le)

theorem Retains.limit [Countable M] (h : Retains G μ) (hi : Ic.omega M ≤ μ)
    (t : StrongLimit μ) : StrongLimit (target G μ) := by
  intro i l
  obtain ⟨b,m⟩ := cover_any hi ((Ic.mk_V i).trans_lt l)
  have s := Ic.below_lt b
  refine (Ic.exp_mono ((Ic.mk_V i).symm.trans_le (Ic.mk_le.mpr m))).trans_lt
    ((h.power s.le).trans_lt (h.nf _ ?_))
  rw [← Ic.exp_mk]
  exact t _ s

theorem Retains.witness [Countable M] (h : Retains G μ) (nk : NoFold G k) (w : Witness k μ) :
    Witness (target G k) (target G μ) := by
  refine ⟨?_,nk _ ((Ic.mk_V _).trans_lt w.lt),h.cofinality w.uncountable w.cf,
    h.limit w.uncountable.le w.limit,le_antisymm ?_ (Ic.succ_le.mpr (Ic.lt_exp _))⟩
  · rw [← om_eq G]
    exact (h.power ((Ic.mk_el _).trans_le w.uncountable.le)).trans_lt (h.nf _ (by
      rw [← Ic.exp_mk,Ic.mk_el]; exact w.large))
  · refine (h.power (Ic.mk_V μ).le).trans (le_trans (lift_le G ?_) (succUp G w.uncountable.le))
    rw [← Ic.exp_mk,Ic.mk_V,Ic.mk_V,w.sch]

end
end Puente.Bounded
