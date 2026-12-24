import Certificado.Marcha

/-!
For a fixed height, count the possible first steps. Transfinite
induction below each such step gives a uniform bound without an
external count of walks. This proves property (5).
-/
namespace Puente.Walk
open StdTypes Set
noncomputable section
variable {M : Type} [SetModel M] [Founded M] {k : Ic M}
  {D : k.succ.V → k.succ.V → Prop} {m : k.cf.V → Ic M}
  {n : Places k} {w q : Values k}

omit [Founded M] in
theorem Rule.same_width (h : Rule k D m n w q) {x z : k.succ.V} (xz : x < z) :
    width D (n x z) z = width D x z := by
  have a := h.next _ _ xz
  unfold width
  congr 1
  funext y
  exact propext ⟨fun p => ⟨p.1,lt_of_not_ge (fun l => (not_le.mpr p.2) (a.2.2 _ p.1 l))⟩,
    fun p => ⟨p.1,p.2.trans_le a.2.1⟩⟩

omit [Founded M] in
theorem Rule.steps (h : Rule k D m n w q) (i : k.cf.V) (z : k.succ.V) :
    num M (fun y => D z y ∧ width D y z ≤ m i) ≤ (m i).succ := by
  have dd := h.rows.df
  refine Partition.segment_bound (X := {y | D z y ∧ width D y z ≤ m i})
    (by unfold width; fun_prop) ?_
  intro y hy
  exact (num_mono (by unfold width; fun_prop) (by fun_prop : Df M (fun x => D z x ∧ x < y))
    (fun _ hx => ⟨hx.1.1,hx.2⟩)).trans hy.2

theorem Rule.small (h : Rule k D m n w q) (hi : Ic.omega M ≤ k)
    (i : k.cf.V) (z : k.succ.V) :
    num M (fun x => x < z ∧ q x z ≤ i) ≤ (m i).succ := by
  have dd := h.rows.df
  have dq := h.dq
  have inf := (Ic.cf_inf hi).trans ((h.size i).1.trans (Ic.lt_succ _).le)
  have wf : WellFounded ((· < ·) : k.succ.V → k.succ.V → Prop) := wellFounded_lt
  induction z using wf.induction with
  | h z ih =>
    refine num_cover inf (by unfold width; fun_prop) (by fun_prop)
      (R := fun y x => x = y ∨ x < y ∧ q x y ≤ i)
      (by fun_prop) (h.steps i z) ?_ ?_
    · intro y hy
      have bound := ih y (h.rows.sub _ _ hy.1)
      refine (num_one_more (by fun_prop) (q := fun x => x < y ∧ q x y ≤ i)
        (by fun_prop) y (fun _ e => e)).trans ?_
      exact (Ic.plus_mono bound).trans_eq (Ic.plus_infinite inf)
    · rintro x ⟨xz,sm⟩
      rw [h.eq x z xz,max_le_iff] at sm
      have next := h.next x z xz
      refine ⟨n x z,⟨next.1,?_⟩,?_⟩
      · rw [h.same_width xz]
        exact (h.label x z xz).1.trans (h.mono sm.1)
      · exact next.2.1.eq_or_lt.imp_right fun l => ⟨l,sm.2⟩

end
end Puente.Walk
