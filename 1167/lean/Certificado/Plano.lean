import Certificado.Iteracion

/-! Initial restrictions including and excluding a given stage. -/
namespace Puente.Prepare.Schedule
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {c : Schedule M} {p q a t : M} {i j : c.J}

theorem Valid.shape (h : c.Valid p) (e : a ε p) : ∃ i : c.J, ∃ t, a = pr i.val.set t := by
  obtain ⟨i,_,g⟩ := h.1 _ e
  exact ⟨i,g⟩

theorem Valid.pass (h : c.Valid p) (i : c.J) : c.Pass c.L p i := h.2 _ trivial

theorem Valid.check (h : c.Valid p) (i : c.J) :
    Coherent (c.L i) (c.W i) (pre p i.val) (row p i.val) := (h.pass i).2.2.2

theorem Valid.width (h : c.Valid p) (i : c.J) : Ic.card (row p i.val) < i.val :=
  (h.pass i).2.2.1.trans_eq (Ic.card_set _)

theorem Valid.span (h : c.Valid p) (i : c.J) : Ic.card (pre p i.val) < i.val := (h.pass i).1

theorem no_terms (h : ∀ t, t ε row p i.val → False) : row p i.val = emp :=
  incl.antisymm (fun _ e => (h _ e).elim) (incl.empty _)

theorem vacant (c : Schedule M) : c.Valid emp := by
  refine ⟨fun a e => (not_mem_emp a e).elim,fun i _ => ?_⟩
  have e : row emp i.val = emp := no_terms fun _ f => not_mem_emp _ (mem_row.mp f)
  rw [Pass,e]
  exact ⟨(pre_sub _ _).card.trans_lt (Ic.card_emp (c.inacc i).inf),Allowed.empty (c.inacc i).inf⟩

theorem Valid.below (h : c.Valid p) (i : c.J) : pre p i.val ε c.L i := by
  apply c.lower.mpr
  refine ⟨⟨?_,fun j l => ?_⟩,h.span i⟩
  · intro x hx
    obtain ⟨j,t,rfl⟩ := h.shape (pre_sub _ _ _ hx)
    exact ⟨j,(pr_pre.mp hx).2,t,rfl⟩
  · unfold Pass
    rw [pre_pre _ (show j.val ≤ i.val from l.le),row_pre _ (show j.val < i.val from l)]
    exact h.pass j

theorem low_eq (h : p ε c.L i) : pre p i.val = p := by
  refine (pre_sub p _).antisymm fun x hx => ?_
  obtain ⟨j,l,t,rfl⟩ := (c.lower.mp h).1.1 x hx
  exact pr_pre.mpr ⟨hx,l⟩

theorem low_empty (h : p ε c.L i) (l : i ≤ j) : row p j.val = emp := by
  conv => lhs; lhs; rw [← low_eq h]
  exact row_pre_empty _ l

theorem low_valid (h : p ε c.L i) : c.Valid p := by
  obtain ⟨r,s⟩ := c.lower.mp h
  refine ⟨fun x hx => ?_,fun j _ => ?_⟩
  · obtain ⟨j,_,e⟩ := r.1 x hx
    exact ⟨j,trivial,e⟩
  rcases lt_or_ge j i with l|l
  · exact r.2 j l
  · rw [Pass,low_empty h l]
    exact ⟨(pre_sub _ _).card.trans_lt (s.trans_le l),Allowed.empty (c.inacc j).inf⟩

def take (p : M) (i : Ic M) := pre p i.succ
def Stays (i : c.J) (p : M) := c.Valid p ∧ take p i.val = p
def Above (i : c.J) (p : M) := c.Valid p ∧ take p i.val = emp

@[fun_prop] theorem take_df {p : A → M} {i : A → Ic M} (dp : Df M p) (di : Df M i) :
    Df M (fun a => take (p a) (i a)) := by unfold take; fun_prop

@[fun_prop] theorem stays_df {p : A → M} {i : A → c.J} (di : Df M i) (dp : Df M p) :
    Df M (fun a => Stays (i a) (p a)) := by unfold Stays; fun_prop

@[fun_prop] theorem above_df {p : A → M} {i : A → c.J} (di : Df M i) (dp : Df M p) :
    Df M (fun a => Above (i a) (p a)) := by unfold Above; fun_prop

theorem pr_take {i j : Ic M} : pr j.set t ε take p i ↔ pr j.set t ε p ∧ j ≤ i := by
  rw [take,pr_pre,Ic.lt_succ_iff]

theorem Valid.restrict (h : c.Valid p) (i : c.J) : Stays i (take p i.val) := by
  refine ⟨⟨?_,fun j _ => ?_⟩,pre_pre _ le_rfl⟩
  · intro a ha
    obtain ⟨j,t,rfl⟩ := h.shape (pre_sub _ _ _ ha)
    exact ⟨j,trivial,t,rfl⟩
  · have l := j.val
    rcases le_or_gt j i with r|r
    · have e := Ic.lt_succ_iff.mpr (show j.val ≤ i.val from r)
      rw [Pass,take,pre_pre _ e.le,row_pre _ e]
      exact h.pass j
    · rw [Pass,take,row_pre_empty _ (Ic.succ_le.mpr (show i.val < j.val from r))]
      exact ⟨(pre_mono (pre_sub _ _) _).card.trans_lt (h.span j),Allowed.empty (c.inacc j).inf⟩

theorem Stays.index (h : Stays i p) (e : pr j.val.set t ε p) : j ≤ i :=
  (pr_take.mp (show pr j.val.set t ε take p i.val by rwa [h.2])).2

theorem Above.index (h : Above i p) (e : pr j.val.set t ε p) : i < j :=
  lt_of_not_ge fun l => not_mem_emp _ (h.2 ▸ (pr_take.mpr ⟨e,show j.val ≤ i.val from l⟩))

theorem Stays.empty (h : Stays i p) (e : i < j) : row p j.val = emp :=
  no_terms fun _ l => e.not_ge (h.index (mem_row.mp l))

theorem Above.empty (h : Above i p) (e : j ≤ i) : row p j.val = emp :=
  no_terms fun _ l => (h.index (mem_row.mp l)).not_ge e

theorem Stays.split (h : Stays i p) : p = un (pre p i.val) (tag i.val (row p i.val)) := by
  apply set_ext
  intro x
  rw [mem_un]
  constructor
  · intro g
    obtain ⟨j,t,rfl⟩ := h.1.shape g
    rcases (h.index (j := j) g).eq_or_lt with rfl|e
    · exact .inr (pr_tag.mpr ⟨rfl,mem_row.mpr g⟩)
    · exact .inl (pr_pre.mpr ⟨g,e⟩)
  · rintro (e|e)
    · exact pre_sub _ _ _ e
    · obtain ⟨_,l,rfl⟩ := mem_tag.mp e
      exact mem_row.mp l

theorem Valid.last (h : c.Valid p) : Stays c.last p := by
  refine ⟨h,(pre_sub _ _).antisymm ?_⟩
  intro x hx
  obtain ⟨i,t,rfl⟩ := h.shape hx
  exact pr_take.mpr ⟨hx,c.upper _⟩

end
end Puente.Prepare.Schedule
