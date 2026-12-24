import Certificado.RangosGenericos

/-! Computing the cofinality of the lifted λ from the marked points. -/
namespace Puente.Mag.Sequence
open OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M A : Type} [SetModel M] [Countable M] {k χ : Ic M} {c : Sequence k χ}
  (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem no_fold_chi : NoFold G χ :=
  fun _ _ _ l => no_fold_small G ((Ic.mk_V _).trans_le (Ic.lt_exp _).le) (l.trans_eq (Ic.mk_V _).symm)

theorem gap : Ic.omega (Ext M G) < target G χ ∧ target G χ < target G k :=
  ⟨(om_eq G).symm.trans_lt (no_fold_chi G _ ((Ic.mk_el _).trans_lt c.high)),
    no_fold G _ ((Ic.mk_V _).trans_lt ((Ic.lt_exp _).trans c.small))⟩

theorem bounded (r : χ.Regular) [Cod (Ext M G) A] [Small (Ext M G) A]
    (s : Ic.mk (Ext M G) A < target G χ) {f : A → Ck M G χ.V} (d : Df (Ext M G) f) :
    ∃ b, ∀ x, f x < b := by
  obtain ⟨b,w,dw,j⟩ := cover_any c.high.le s
  have : Nonempty (Ck M G χ.V) := ⟨up (χ.V_pos c.high.le).some⟩
  obtain ⟨u,du,h⟩ := choice (M := Ext M G)
    (R := fun y : Ck M G (Below b) => fun z : Ck M G χ.V => ∀ x, w x = y → f x = z)
    (by fun_prop) (by
      intro y
      by_cases e : ∃ x, w x = y
      · obtain ⟨x,rfl⟩ := e
        exact ⟨f x,fun _ l => congrArg f (j l)⟩
      exact ⟨this.some,fun x l => (e ⟨x,l⟩).elim⟩)
  have old_u := old (G := G) ((Ic.below_lt b).le.trans (Ic.lt_exp _).le)
    ((Ic.mk_V χ).trans_le (Ic.lt_exp _).le) ⟨u,du⟩
  obtain ⟨a,z⟩ := r.bdd_map (Ic.below_lt b) old_u
  exact ⟨up a,fun x => (h (w x) x rfl).trans_lt (show u (w x) < up a from z (dn (w x)))⟩

theorem cof (r : χ.Regular) : (target G k).cf = target G χ := by
  obtain ⟨f,df,m,l,_⟩ := climbs G
  obtain ⟨g,dg,n,s⟩ := Checked.ord_iso (no_fold G)
  have e : ∀ a, ∃ i, a < g (f i) := by
    intro a
    obtain ⟨b,rfl⟩ := s a
    obtain ⟨i,u⟩ := l b
    exact ⟨i,n u⟩
  apply le_antisymm
  · let p (x : (target G k).V) := ∃ i, g (f i) = x
    have d : Df (Ext M G) p := by unfold p; fun_prop
    have u : Cof p := fun x => (e x).elim fun i t => ⟨_,⟨i,rfl⟩,t.le⟩
    exact (Ic.cf_le_num d u).trans ((num_range (p := fun _ => True) (by fun_prop) d
      (f := fun i => g (f i)) (by fun_prop) (fun _ ⟨i,t⟩ => ⟨i,trivial,t⟩)).trans_eq num_all)
  · by_contra! h
    obtain ⟨u,du,y⟩ := Ic.cofinal_map ((gap G).1.trans (gap G).2).le
    obtain ⟨v,dv,w⟩ := choice (M := Ext M G) (R := fun x i => u x < g (f i))
      (by fun_prop) (fun x => e (u x))
    obtain ⟨b,z⟩ := bounded G r ((Ic.mk_V _).trans_lt h) dv
    obtain ⟨a,t⟩ := y (g (f b))
    exact ((t.trans_lt (w a)).trans (n (m (z a)))).false

end
end Puente.Mag.Sequence
