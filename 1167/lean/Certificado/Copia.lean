import Certificado.Guardas

/-! Mask all terms above a cut without enlarging any initial support. -/
namespace Puente.Prepare.Schedule
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {p q r x y u : M} {i j : c.J}

theorem mimics_of (h : ∀ j : c.J, ∀ t, t ε row q j.val →
    t ε row p j.val ∨ ∃ u, incl u (pre p j.val) ∧ guard (c.L j) (c.W j) u t ε row p j.val) :
    c.Mimics p q := by
  rintro j a ha l _ b hb d ⟨t,ht,g⟩
  rcases h j t ht with e|⟨u,e,g'⟩
  · exact ⟨_,e,g⟩
  · exact ⟨_,g',(guard_iff ha hb).mpr ⟨e.trans l,g⟩⟩

structure Mask (i : c.J) (r q : M) : Prop where
  mem : ∀ a, a ε q ↔ ∃ j : c.J, i < j ∧ ∃ t, t ε row r j.val ∧
    a = pr j.val.set (guard (c.L j) (c.W j) (take r i.val) t)
  span : ∀ j : c.J, Ic.card (pre q j.val) ≤ Ic.card (pre r j.val)

theorem Valid.mask (hr : c.Valid r) (i : c.J) : ∃ q, Mask i r q := by
  let f (j : c.J) (t : M) := pr j.val.set (guard (c.L j) (c.W j) (take r i.val) t)
  obtain ⟨g,dg,hg⟩ := choice (M := M)
    (R := fun a : El r => fun b => ∀ j : c.J, ∀ t, a.val = pr j.val.set t → b = f j t)
    (by unfold f; fun_prop) fun a => by
      obtain ⟨j,t,e⟩ := hr.shape a.property
      refine ⟨f j t,fun l u w => ?_⟩
      obtain ⟨k,v⟩ := pr_inj.mp (e.symm.trans w)
      rw [show j = l from Subtype.ext (label.mp k),v]
  let d (a : El r) := ∃ j : c.J, i < j ∧ ∃ t, a.val = pr j.val.set t
  have dd : Df M d := by unfold d; fun_prop
  let q : M := slice d g
  have h (a : M) : a ε q ↔ ∃ j : c.J, i < j ∧ ∃ t, t ε row r j.val ∧ a = f j t := by
    rw [show q = _ from rfl,mem_slice dd dg]
    constructor
    · rintro ⟨z,⟨j,l,t,e⟩,rfl⟩
      exact ⟨j,l,t,mem_row.mpr (e ▸ z.property),hg z j t e⟩
    · rintro ⟨j,l,t,m,rfl⟩
      let z : El r := ⟨_,mem_row.mp m⟩
      exact ⟨z,⟨j,l,t,rfl⟩,(hg z j t rfl).symm⟩
  refine ⟨q,h,fun j => ?_⟩
  let k := fun a : El (pre r j.val) => g ⟨a.val,pre_sub _ _ _ a.property⟩
  have dk : Df M k := by unfold k; fun_prop
  have hh : incl (pre q j.val) (img k) := by
    intro a ha
    obtain ⟨l,e,t,m,rfl⟩ := (h a).mp (pre_sub _ _ _ ha)
    have w : l < j := (pr_pre.mp (show pr l.val.set _ ε pre q j.val from ha)).2
    let z : El (pre r j.val) := ⟨_,pr_pre.mpr ⟨mem_row.mp m,w⟩⟩
    exact (mem_img dk).mpr ⟨z,(hg ⟨_,mem_row.mp m⟩ l t rfl).symm⟩
  refine hh.card.trans (Ic.card_le.mpr ?_)
  refine Emb.of_surj (g := fun a => (⟨k a,(mem_img dk).mpr ⟨a,rfl⟩⟩ : El (img k)))
    (by fun_prop) fun b => ?_
  obtain ⟨a,e⟩ := (mem_img dk).mp b.property
  exact ⟨a,Subtype.ext e.symm⟩

namespace Mask
variable (h : Mask i r q)
include h

theorem at_row : x ε row q j.val ↔ i < j ∧
    ∃ t, t ε row r j.val ∧ x = guard (c.L j) (c.W j) (take r i.val) t := by
  rw [mem_row,h.mem]
  constructor
  · rintro ⟨l,e,t,g,k⟩
    obtain ⟨a,b⟩ := pr_inj.mp k
    obtain rfl : j = l := Subtype.ext (label.mp a)
    exact ⟨e,t,g,b⟩
  · rintro ⟨e,t,g,rfl⟩
    exact ⟨_,e,t,g,rfl⟩

theorem insert (l : i < j) (m : x ε row r j.val) :
    guard (c.L j) (c.W j) (take r i.val) x ε row q j.val :=
  (h.at_row).mpr ⟨l,x,m,rfl⟩

theorem width (j : c.J) : Ic.card (row q j.val) ≤ Ic.card (row r j.val) := by
  have d : Df M (guard (c.L j) (c.W j) (take r i.val)) := by fun_prop
  apply le_trans _ (Ic.card_send d)
  exact incl.card fun _ e => (mem_send d).mpr (h.at_row.mp e).2

theorem past : take q i.val = emp := by
  refine incl.antisymm ?_ (incl.empty _)
  intro x hx
  obtain ⟨j,l,t,_,rfl⟩ := (h.mem x).mp (pre_sub _ _ _ hx)
  exact (l.not_ge (pr_take.mp hx).2).elim

theorem dominates (e : incl q p) (a : incl (take r i.val) p) : c.Mimics p r := by
  refine mimics_of fun j t ht => ?_
  rcases le_or_gt j i with l|l
  · exact .inl (mem_row.mpr (a _ (pr_take.mpr ⟨mem_row.mp ht,l⟩)))
  · refine .inr ⟨take r i.val,?_,row_mono e _ _ (h.insert l ht)⟩
    intro u hu
    exact mem_pre.mpr ⟨a _ hu,(mem_pre.mp (pre_le r
      (Ic.succ_le.mpr (show i.val < j.val from l)) _ hu)).2⟩

theorem prefix_sim (e : incl (pre q j.val) p) (a : incl (take r i.val) p) :
    c.Mimics p (pre r j.val) := by
  refine mimics_of fun l t ht => ?_
  obtain ⟨v,f⟩ := pr_pre.mp (mem_row.mp ht)
  rcases le_or_gt l i with z|z
  · exact .inl (mem_row.mpr (a _ (pr_take.mpr ⟨v,z⟩)))
  · refine .inr ⟨take r i.val,?_,mem_row.mpr (e _ (pr_pre.mpr
      ⟨mem_row.mp (h.insert z (mem_row.mpr v)),f⟩))⟩
    intro u hu
    exact mem_pre.mpr ⟨a _ hu,(mem_pre.mp (pre_le r
      (Ic.succ_le.mpr (show i.val < l.val from z)) _ hu)).2⟩

end Mask
end
end Puente.Prepare.Schedule
