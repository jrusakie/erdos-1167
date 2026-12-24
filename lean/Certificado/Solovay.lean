import Certificado.ReflejoSCH

/-!
The singular witness in the Cohen extension. The proof uses a larger
but explicit local bound than the one in Erdos1167.Solovay: the extra
powers give a single transitive support for collapse computations.
-/
namespace Puente
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k μ : Ic M}

structure Witness (k μ : Ic M) : Prop where
  large : (Ic.omega M).exp < μ
  lt : μ < k
  cf : μ.cf = Ic.omega M
  limit : ∀ i, i < μ → i.exp < μ
  sch : μ.exp = μ.succ

namespace Witness

theorem uncountable (w : Witness k μ) : Ic.omega M < μ := (Ic.lt_exp _).trans w.large
theorem regular (w : Witness k μ) : μ.succ.Regular := Ic.regular_next w.uncountable.le
theorem room (w : Witness k μ) (a : k.Inacc) : μ.succ < k :=
  w.sch.symm.trans_lt (a.limit _ w.lt)

end Witness

namespace Sky
variable {t : Sky k}

theorem reflected (a : k.Inacc) (sch : k.beth.exp = k.beth.succ)
    (e : ∀ b : Ic M, b ≤ k.beth.succ → b.set ε t.Y ∧ pow b.set ε t.Y) :
    ∃ μ, Witness k μ := by
  let θ := k.beth
  have l := Ic.lt_succ θ
  have h := (e θ l.le).1
  have b := (e k (k.lt_beth.trans l).le).1
  have sm := a.limit _ (a.limit _ a.uncountable)
  have w : ∀ᶠ s in t.D, (Ic.omega M).exp < Ic.card (pi s.val (k.stage Om.zero).set) := by
    rw [Ic.stage_zero]
    have z := fixed_ord (Ic.lt_def.mp sm) b
    have r := carries (x := (Ic.omega M).exp.exp.set) b (by simpa only [Ic.card_set] using sm.le)
    filter_upwards [z,r] with s h1 h2
    rw [h1,Ic.card_set] at h2
    exact (Ic.lt_exp _).trans_le h2
  have g : ∀ᶠ s in t.D, ∀ n : Om M,
      (Ic.card (pi s.val (k.stage n).set)).exp ≤ Ic.card (pi s.val (k.stage (Om.succ n)).set) := by
    refine t.u.meet (I := Om M) ((Ic.mk_el _).trans_lt a.uncountable) _ (by fun_prop) fun n => ?_
    exact carries_pow (e _ ((k.stage_le n).trans l.le)).2 (e _ ((k.stage_le _).trans l.le)).1
      (by rw [Ic.card_set,Ic.card_set,Ic.stage_succ])
  have u := carries_pow (e _ l.le).2 (e _ le_rfl).1
    (by rw [Ic.card_set,Ic.card_set]; exact sch.le)
  obtain ⟨s,r,f,j,v,q⟩ := (w.and (g.and (u.and ((succ_bound h).and (t.shrink θ.set))))).exists
  let m := Ic.card (pi s.val θ.set)
  let d (n : Om M) := Ic.card (pi s.val (k.stage n).set)
  have dd : Df M d := by unfold d; fun_prop
  have below (n) : d n ≤ m := (Trace.incl_pi _ (Ic.subset (k.stage_le n))).card
  have ls (n) : d n < m := (Ic.lt_exp _).trans_le ((f n).trans (below _))
  have large := r.trans_le (below Om.zero)
  have h0 := ((Ic.lt_exp _).trans r).le
  have unb (i : Ic M) (l : i < m) : ∃ n, i < d n := stage_strict a.inf l h0
  refine ⟨m,large,q,Ic.cf_of_seq ((Ic.lt_exp _).trans large) dd ls unb,?_,
    le_antisymm (j.trans v) (Ic.succ_le.mpr (Ic.lt_exp _))⟩
  intro i hi
  obtain ⟨n,t⟩ := unb i hi
  exact (Ic.exp_mono t.le).trans_lt ((f n).trans_lt (ls _))

end Sky

theorem PartialSC.witness (p : PartialSC k (k.beth.tower 3)) : ∃ μ, Witness k μ := by
  have b := k.lt_beth.le.trans (k.beth.tower_ge 3)
  have a := p.inacc b
  have l : k.beth.succ ≤ k.beth.exp := Ic.succ_le.mpr (Ic.lt_exp _)
  have e : k.beth.tower 3 = k.beth.exp.exp.exp := by
    rw [show 3 = 2+1 from rfl,Ic.tower_succ,show 2 = 1+1 from rfl,Ic.tower_succ,
      show 1 = 0+1 from rfl,Ic.tower_succ,Ic.tower_zero]
  have z : k.beth.succ ≤ k.beth.tower 3 :=
    l.trans ((Ic.lt_exp _).le.trans ((Ic.lt_exp _).le.trans_eq e.symm))
  have sch := Solovay.sch a (p.2 _ ((Ic.mk_V _).trans_le z))
  obtain ⟨t,h⟩ := sky_bounded (l := k.beth.succ) (p.2 _ (by
    rw [Ic.mk_el,← Ic.exp_eq,← Ic.exp_eq,Ic.card_set,e]
    exact Ic.exp_mono (Ic.exp_mono l)))
  exact Sky.reflected a sch h

end
end Puente
