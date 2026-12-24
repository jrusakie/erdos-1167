import Certificado.Saltos

/-!
Eventual agreement below a limit. At accumulation points the square
trace makes the first moves identical. Across a gap, the walk first
goes to the same point as the walk to the limit.
-/
namespace Puente.Walk
open StdTypes Set
noncomputable section
variable {M : Type} [SetModel M] [Founded M] {k : Ic M}
  {D : k.succ.V → k.succ.V → Prop} {m : k.cf.V → Ic M}
  {n : Places k} {w q : Values k}

omit [Founded M] in
theorem Rule.agree (h : Rule k D m n w q) {x z y t : k.succ.V} (xz : x < z) (yt : y < t)
    (e : width D x z = width D y t) : w x z = w y t := by
  have a := h.label _ _ xz
  have b := h.label _ _ yt
  exact le_antisymm (a.2 _ (e.trans_le b.1)) (b.2 _ (e.symm.trans_le a.1))

omit [Founded M] in
theorem Rule.trace (h : Rule k D m n w q) {d z : k.succ.V} (dz : d < z)
    (acc : Acc (D z) d) {x : k.succ.V} (xd : x < d) : q x z = q x d := by
  have tr := h.rows.trace z d dz acc
  have a := h.next _ _ xd
  have b := h.next _ _ (xd.trans dz)
  have le := b.2.2 _ ((tr _).mp a.1).1 a.2.1
  have eq : n x z = n x d := le_antisymm le (a.2.2 _ ((tr _).mpr
    ⟨b.1,le.trans_lt (h.rows.sub _ _ a.1)⟩) b.2.1)
  have size : width D x z = width D x d := by
    unfold width
    congr 1
    funext y
    exact propext ⟨fun p => ⟨(tr _).mpr ⟨p.1,p.2.trans xd⟩,p.2⟩,
      fun p => ⟨((tr _).mp p.1).1,p.2⟩⟩
  rw [h.eq _ _ (xd.trans dz),h.eq _ _ xd,eq,h.agree (xd.trans dz) xd size]

omit [Founded M] in
theorem Rule.gap (h : Rule k D m n w q) {d z : k.succ.V} (dz : d < z)
    (ld : Limit d) (na : ¬ Acc (D z) d) :
    ∃ b, b < d ∧ ∀ x, b < x → x < d → q x z = max (w d z) (q x (n d z)) := by
  have missing : ¬ ∀ b, b < d → ∃ y, D z y ∧ b < y ∧ y < d := fun h => na ⟨ld.1,h⟩
  push Not at missing
  obtain ⟨b,bd,hb⟩ := missing
  refine ⟨b,bd,fun x bx xd => ?_⟩
  have a := h.next _ _ dz
  have c := h.next _ _ (xd.trans dz)
  have eq : n x z = n d z := le_antisymm (c.2.2 _ a.1 (xd.le.trans a.2.1))
    (a.2.2 _ c.1 (hb _ c.1 (bx.trans_le c.2.1)))
  have size : width D x z = width D d z := by
    rw [← h.same_width (xd.trans dz),eq,h.same_width dz]
  rw [h.eq _ _ (xd.trans dz),eq,h.agree (xd.trans dz) dz size]

theorem Rule.coherence (h : Rule k D m n w q) (hi : Ic.omega M ≤ k)
    (d z : k.succ.V) (ld : Limit d) (dz : d < z) :
    ∃ b s, b < d ∧ ∀ x, b < x → x < d → q x z = max s (q x d) := by
  have wf : WellFounded ((· < ·) : k.succ.V → k.succ.V → Prop) := wellFounded_lt
  induction z using wf.induction with
  | h z ih =>
    by_cases acc : Acc (D z) d
    · obtain ⟨a,ad⟩ := ld.1
      obtain ⟨b⟩ := k.cf.V_pos (Ic.cf_inf hi)
      obtain ⟨s,_,hs⟩ := IWO.min (M := M) (p := fun _ : k.cf.V => True) (by fun_prop) ⟨b,trivial⟩
      exact ⟨a,s,ad,fun x _ xd => (h.trace dz acc xd).trans (max_eq_right (hs _ trivial)).symm⟩
    obtain ⟨b,bd,hb⟩ := h.gap dz ld acc
    have nd := h.next d z dz
    rcases nd.2.1.eq_or_lt with e|l
    · exact ⟨b,w d z,bd,fun x bx xd => by rw [hb x bx xd,← e]⟩
    obtain ⟨u,s,ud,hu⟩ := ih _ (h.rows.sub _ _ nd.1) l
    refine ⟨max b u,max (w d z) s,max_lt bd ud,fun x l xd => ?_⟩
    rw [hb x ((le_max_left _ _).trans_lt l) xd,hu x ((le_max_right _ _).trans_lt l) xd,max_assoc]

structure Guide (k : Ic M) (q : Values k) : Prop where
  df : Df M (fun z : k.succ.V × k.succ.V => q z.1 z.2)
  small : ∀ i, ∃ v, k.cf ≤ v ∧ v < k ∧ ∀ z, num M (fun x => x < z ∧ q x z ≤ i) ≤ v
  trace : ∀ d z, Limit d → d < z → ∃ b s, b < d ∧
    ∀ x, b < x → x < d → q x z = max s (q x d)

theorem guide (sing : k.Singular) (sq : Square k) : ∃ q, Guide k q := by
  obtain ⟨_,m,_,_,q,h⟩ := march sing sq
  refine ⟨q,h.dq,fun i => ?_,h.coherence sing.inf⟩
  have l := (h.size i).1
  exact ⟨_,l.trans (Ic.lt_succ _).le,sing.limit ((Ic.cf_inf sing.inf).trans l)
    (h.size i).2,h.small sing.inf i⟩

end
end Puente.Walk
