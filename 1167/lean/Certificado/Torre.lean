import Certificado.Maestra

/-! Explicit bounds on the preparation before the generic is fixed. -/
namespace Puente
open Filter Trace Prepare
noncomputable section

variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {k l : Ic M} {x y : M}

namespace Ic
def tower (k : Ic M) (n : ℕ) := card (coords n k.set)

@[simp] theorem tower_zero (k : Ic M) : k.tower 0 = k := card_set k
theorem tower_succ (k : Ic M) (n : ℕ) : k.tower (n+1) = (k.tower n).exp := by
  rw [tower,tower,coords,Function.iterate_succ_apply',exp_eq]
  rfl

theorem tower_mono (k : Ic M) : Monotone k.tower :=
  monotone_nat_of_le_succ (fun n => by rw [tower_succ]; exact (lt_exp _).le)

theorem tower_ge (k : Ic M) (n : ℕ) : k ≤ k.tower n :=
  (tower_zero k).symm.trans_le (tower_mono k (Nat.zero_le n))

theorem tower_hi (h : omega M ≤ k) (n : ℕ) : omega M ≤ k.tower n := h.trans (tower_ge _ _)

theorem tower_bound (h : l.Inacc) (e : k < l) (n : ℕ) : k.tower n < l :=
  coords_lt h ((card_set _).trans_lt e) n

theorem tower_pair (hi : omega M ≤ k) {n : ℕ} (a : card x ≤ k.tower n) (b : card y ≤ k.tower n) :
    card (pairSpace x y) ≤ k.tower (n+2) := by
  rw [pairSpace,← exp_eq,← exp_eq,tower_succ,tower_succ]
  exact exp_mono (exp_mono (card_un (tower_hi hi _) a b))

theorem tower_rect_pool (hi : omega M ≤ k) {n : ℕ} (a : card x ≤ k) (b : card y ≤ k.tower n) :
    card (pool x y) ≤ k.tower (n+1) := by
  have i := tower_hi hi n
  apply (pool_sub _ _).card.trans
  rw [← exp_eq,tower_succ]
  exact exp_mono (rect_card i (a.trans (k.tower_ge _)) (rect_card i b (props.trans i)))

theorem tower_pool (hi : omega M ≤ k) {n : ℕ} (a : card x ≤ k) (b : card y ≤ k.tower n) :
    card (pool x y) ≤ k.tower (n+5) :=
  (tower_rect_pool hi a b).trans (k.tower_mono (by omega))

theorem tower_fn (hi : omega M ≤ k) {n : ℕ} (a : mk M A ≤ k.tower n) (b : mk M B ≤ k.tower n) :
    mk M (Fn M A B) ≤ k.tower (n+1) := by
  rw [tower_succ]
  exact fn_le (tower_hi hi _) a (b.trans (lt_exp _).le)

end Ic

namespace Prepare.Schedule
variable {c : Schedule M} {i j : c.J}

theorem group_size (i : c.J) : Ic.card (group i) ≤ i.val.tower (c.depth+6) := by
  let L := c.L i
  let U := tag i.val (pool L (c.W i))
  have lo : Ic.card (sUn L) ≤ i.val := by
    refine Ic.covered (c.inacc i).inf (p := fun _ : El L => True) (by fun_prop)
      (f := fun z => z.val) (by fun_prop) ?_
      (fun z _ => (c.lower.mp z.property).2.le) ?_
    · rw [num_all,Ic.mk_el]
      exact c.lower_size _
    · intro a ha
      obtain ⟨b,hb,g⟩ := mem_sUn.mp ha
      exact ⟨⟨b,hb⟩,trivial,g⟩
  have top : Ic.card U ≤ i.val.tower (c.depth+5) :=
    card_tag.trans (Ic.tower_pool (c.inacc i).inf (c.lower_size _) (n := c.depth) le_rfl)
  have incl' : incl (group i) (pow (un (sUn L) U)) := by
    intro p hp
    obtain ⟨z,hz,R,hR,_,rfl⟩ := (decideGroup i).mp hp
    refine mem_pow.mpr fun x hx => mem_un.mpr ?_
    rcases mem_un.mp hx with g|g
    · exact .inl (mem_sUn.mpr ⟨z,hz,g⟩)
    · obtain ⟨a,ha,rfl⟩ := mem_tag.mp g
      exact .inr (pr_tag.mpr ⟨rfl,mem_pow.mp hR _ ha⟩)
  apply incl'.card.trans
  rw [← Ic.exp_eq,Ic.tower_succ]
  exact Ic.exp_mono (Ic.card_un (Ic.tower_hi (c.inacc i).inf _) (lo.trans (Ic.tower_ge _ _)) top)

theorem group_lt (e : i < j) : Ic.card (group i) < j.val :=
  (group_size i).trans_lt (Ic.tower_bound (c.inacc j) e _)

theorem poset_size (c : Schedule M) : Ic.card c.poset ≤ c.k.tower (c.depth+6) := by
  rw [← last_group]
  exact group_size c.last

end Prepare.Schedule

namespace Sky
variable {t : Sky k}

theorem count_any (t : Sky k) (x : M) :
    ∀ᶠ s in t.D, Ic.card (pick x (fun y => y ε s.val)) ≤ Ic.card (pi s.val x) := by
  filter_upwards [t.faithful] with s h
  have d : Df M (fun y => y ε s.val) := by fun_prop
  refine Ic.card_le.mpr ⟨fun a => ⟨pi s.val a.val,
    into ((mem_pick d).mp a.property).2 ((mem_pick d).mp a.property).1⟩,
    by fun_prop,fun a b e => ?_⟩
  exact Subtype.ext ((h _ ((mem_pick d).mp a.property).2 _ ((mem_pick d).mp b.property).2).1.mp
    (congrArg (fun z : El (pi s.val x) => z.val) e))

theorem count (_hx : x ε t.Y) :
    ∀ᶠ s in t.D, Ic.card (pick x (fun y => y ε s.val)) ≤ Ic.card (pi s.val x) :=
  t.count_any x

theorem Full.count (f : t.Full) (l : k.set ε t.Y) (hx : x ε t.Y) {n : ℕ}
    (m : Ic.card x ≤ k.tower n) :
    ∀ᶠ s in t.D, Ic.card (pick x (fun y => y ε s.val)) ≤ (t.crit s).tower n := by
  filter_upwards [Sky.count hx,f.le hx (f.coords l n),f.coords_eq l n,f.initial l] with s a b d e
  apply a.trans
  rw [Ic.tower,crit,e,← d]
  exact b.mpr m

end Sky
end
end Puente
