import Certificado.Plano

/-! Composition at a single step and complete initial restrictions. -/
namespace Puente.Prepare.Schedule
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {p q r x R : M} {i j : c.J}

theorem atop (l : p ε c.L i) (h : Allowed i.val.set (c.L i) (c.W i) p R) :
    Stays i (un p (tag i.val R)) := by
  have shape : ∀ a, a ε un p (tag i.val R) → ∃ j : c.J, j ≤ i ∧ ∃ t, a = pr j.val.set t := by
    intro a ha
    rcases mem_un.mp ha with e|e
    · obtain ⟨j,f,t,rfl⟩ := (c.lower.mp l).1.1 _ e
      exact ⟨j,f.le,t,rfl⟩
    · obtain ⟨t,_,rfl⟩ := mem_tag.mp e
      exact ⟨i,le_rfl,t,rfl⟩
  refine ⟨⟨fun a ha => ?_,fun j _ => ?_⟩,(pre_sub _ _).antisymm ?_⟩
  · obtain ⟨j,_,e⟩ := shape a ha
    exact ⟨j,trivial,e⟩
  · have g := (c.lower.mp l).2
    rcases lt_trichotomy j i with e|rfl|e
    · have r : row (tag i.val R) j.val = emp :=
        no_terms fun _ he => e.ne (Subtype.ext (pr_tag.mp (mem_row.mp he)).1)
      rw [Pass,pre_un,pre_tag _ (show j.val ≤ i.val from e.le),un_empty,row_un,r,un_empty]
      exact (low_valid l).pass j
    · rw [Pass,pre_un,pre_tag _ le_rfl,un_empty,low_eq l,row_un,low_empty l le_rfl,row_tag,empty_un]
      exact ⟨g,h⟩
    · have r : row (tag i.val R) j.val = emp :=
        no_terms fun _ he => e.ne (Subtype.ext (pr_tag.mp (mem_row.mp he)).1.symm)
      rw [Pass,row_un,r,un_empty,low_empty l e.le]
      have m := (h.2.1.trans_eq (Ic.card_set i.val)).trans_le (show i.val ≤ j.val from e.le)
      exact ⟨(pre_sub _ _).card.trans_lt ((c.inacc j).un_lt (g.trans_le e.le)
        (card_tag.trans_lt m)),Allowed.empty (c.inacc j).inf⟩
  · intro a ha
    obtain ⟨j,e,t,rfl⟩ := shape a ha
    exact pr_take.mpr ⟨ha,e⟩

theorem stays_iff :
    Stays i x ↔ ∃ p, p ε c.L i ∧ ∃ R, R ε pow (pool (c.L i) (c.W i)) ∧
      Allowed i.val.set (c.L i) (c.W i) p R ∧ x = un p (tag i.val R) := by
  constructor
  · intro h
    have e := (h.1.pass i).2
    exact ⟨_,h.1.below i,_,mem_pow.mpr e.1,e,h.split⟩
  · rintro ⟨p,h,R,_,e,rfl⟩
    exact atop h e

theorem Valid.union_of (hp : c.Valid p) (hq : c.Valid q)
    (h : ∀ i : c.J, Coherent (c.L i) (c.W i) (pre (un p q) i.val) (row (un p q) i.val)) :
    c.Valid (un p q) := by
  refine ⟨fun a e => (mem_un.mp e).elim (hp.1 _) (hq.1 _),fun i _ => ?_⟩
  refine ⟨?_,?_,?_,h i⟩
  · rw [pre_un]
    exact (c.inacc i).un_lt (hp.span i) (hq.span i)
  · rw [row_un]
    exact (hp.pass i).2.1.join (hq.pass i).2.1
  · rw [row_un,Ic.card_set]
    exact (c.inacc i).un_lt (hp.width i) (hq.width i)

theorem Valid.merge (hp : c.Valid p) (hq : c.Valid q)
    (h : ∀ i : c.J, incl (row p i.val) (row q i.val) ∨ incl (row q i.val) (row p i.val)) :
    c.Valid (un p q) := by
  refine hp.union_of hq fun i => ?_
  rw [row_un]
  rcases h i with a|a
  · exact (hq.check i).mono (pre_mono (incl.right _ _) _) (a.join (incl.refl _))
  · exact (hp.check i).mono (pre_mono (incl.left _ _) _) ((incl.refl _).join a)

theorem Valid.fill (hp : c.Valid p) (l : q ε c.L i) (h : incl (pre p i.val) q) :
    c.Valid (un p q) := by
  refine hp.merge (low_valid l) fun j => ?_
  rcases lt_or_ge j i with e|e
  · apply Or.inl
    have r := row_mono h j.val
    rwa [row_pre _ (show j.val < i.val from e)] at r
  · rw [low_empty l e]
    exact .inr (incl.empty _)

theorem Valid.extend (hp : c.Valid p) (s : Stays i q) (h : incl (take p i.val) q) :
    c.Valid (un p q) := by
  refine hp.merge s.1 fun j => ?_
  rcases le_or_gt j i with e|e
  · exact .inl fun _ a => mem_row.mpr (h _ (pr_take.mpr ⟨mem_row.mp a,e⟩))
  · rw [s.empty e]
    exact .inr (incl.empty _)

theorem Above.glue (hp : Above i p) (s : Stays i q) : c.Valid (un p q) :=
  hp.1.extend s (by rw [hp.2]; exact incl.empty _)

theorem Above.initial (hp : Above i p) (s : Stays i q) :
    take (un p q) i.val = q := by
  rw [take,pre_un,← take,← take,hp.2,s.2,empty_un]

theorem Above.vacant (i : c.J) : Above i emp := ⟨c.vacant,
  (pre_sub _ _).antisymm (incl.empty _)⟩

end
end Puente.Prepare.Schedule
