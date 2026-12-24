import Certificado.Predensos

/-! A window below an inaccessible stage has size strictly below that
stage. Taking the union over all bounds gives the non-strict estimate
for the whole initial iteration. -/
namespace Puente.Prepare
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {x y : M}

theorem props : Ic.card (all M Prop) ≤ Ic.omega M :=
  (Ic.mk_le.mpr (Sq.of_inf (Ic.V_infinite (Ic.omega M) le_rfl)).prop_le).trans_eq (Ic.mk_V _)

theorem coords_lt (h : k.Inacc) (l : Ic.card x < k) (n : ℕ) : Ic.card (coords n x) < k := by
  induction n with
  | zero => exact l
  | succ n ih =>
    rw [coords,Function.iterate_succ_apply']
    exact h.pow_lt ih

theorem rect_lt (h : k.Inacc) (l : Ic.card x < k) (m : Ic.card y < k) :
    Ic.card (rectangle x y) < k := (rectangle_sub _ _).card.trans_lt (h.space l m)

theorem pool_lt (h : k.Inacc) (l : Ic.card x < k) (m : Ic.card y < k) :
    Ic.card (pool x y) < k :=
  (pool_sub _ _).card.trans_lt (h.pow_lt (rect_lt h l (rect_lt h m (props.trans_lt h.uncountable))))

namespace Schedule
variable {c : Schedule M} {i j : c.J} {p : M}

def window (c : Schedule M) (x : M) : M :=
  pow (sUn (slice (fun j : c.J => j.val.set ε x) (c.alphabet c.L)))

@[fun_prop] theorem window_df {x : A → M} (dx : Df M x) :
    Df M (fun a => c.window (x a)) := by unfold window; fun_prop

theorem in_window : p ε c.window x ↔
    ∀ a, a ε p → ∃ j : c.J, j.val.set ε x ∧ a ε c.alphabet c.L j := by
  have d : Df M (fun j : c.J => j.val.set ε x) := by fun_prop
  have g : Df M (c.alphabet c.L) := by fun_prop
  rw [window,mem_pow]
  apply forall_congr'
  intro a
  refine imp_congr_right fun _ => ?_
  rw [mem_sUn]
  constructor
  · rintro ⟨y,h,e⟩
    obtain ⟨j,l,rfl⟩ := (mem_slice d g).mp h
    exact ⟨_,l,e⟩
  · rintro ⟨j,l,e⟩
    exact ⟨_,(mem_slice d g).mpr ⟨j,l,rfl⟩,e⟩

theorem each_window (h : p ε c.L i) : ∃ x, x ε i.val.set ∧ p ε c.window x := by
  obtain ⟨g,l⟩ := c.lower.mp h
  obtain ⟨f,df,hf⟩ := choice (M := M)
    (R := fun a : El p => fun v : i.val.V => ∃ j : c.J, v.val.val = j.val.set ∧ a.val ε c.alphabet c.L j)
    (by fun_prop) fun a => by
      obtain ⟨j,hj,e⟩ := c.letter g a.property
      exact ⟨⟨j.val.val,hj⟩,j,rfl,e⟩
  obtain ⟨b,hb⟩ := (c.inacc i).bdd_map ((Ic.mk_el _).trans_lt l) df
  refine ⟨b.val.val,b.2,in_window.mpr fun a ha => ?_⟩
  obtain ⟨j,e,m⟩ := hf ⟨a,ha⟩
  exact ⟨j,by rw [← e]; exact hb _,m⟩

theorem indices (c : Schedule M) (x : M) : num M (fun j : c.J => j.val.set ε x) ≤ Ic.card x := by
  apply Ic.card_le.mpr
  apply Emb.of_subset
  intro z hz
  obtain ⟨j,rfl,e⟩ := (mem_compr (by fun_prop : Df M (fun j : c.J => j.val.set ε x))).mp hz
  exact e

theorem early (h : x ε i.val.set) (g : j.val.set ε x) : j < i :=
  i.val.on.1 _ h _ g

theorem window_lt_aux (s : x ε i.val.set)
    (ih : ∀ j : c.J, j < i → Ic.card (c.L j) ≤ j.val) :
    Ic.card (c.window x) < i.val := by
  have hi := c.inacc i
  have len := (c.indices x).trans_lt ((Ic.mem_iff (i.val.on.mem s) _).mp s)
  apply hi.pow_lt
  refine Ic.covered_lt hi (by fun_prop) (f := c.alphabet c.L) (by fun_prop) len ?_ ?_
  · intro j hj
    have e : j.val < i.val := early s hj
    exact card_tag.trans_lt (pool_lt hi ((ih j e).trans_lt e)
      (coords_lt hi ((Ic.card_set j.val).trans_lt e) c.depth))
  · intro a ha
    obtain ⟨y,hy,g⟩ := mem_sUn.mp ha
    obtain ⟨j,hj,rfl⟩ := (mem_slice (by fun_prop : Df M (fun j : c.J => j.val.set ε x))
      (by fun_prop : Df M (c.alphabet c.L))).mp hy
    exact ⟨j,hj,g⟩

theorem lower_size (c : Schedule M) (i : c.J) : Ic.card (c.L i) ≤ i.val := by
  refine (IWO.wo (M := M) (α := c.J)).ind (p := fun j => Ic.card (c.L j) ≤ j.val)
    (by fun_prop) ?_ i
  intro j ih
  refine Ic.covered (c.inacc j).inf (p := fun _ : El j.val.set => True) (by fun_prop)
    (f := fun x => c.window x.val) (by fun_prop) ?_ (fun x _ => (window_lt_aux x.2 ih).le) ?_
  · rw [num_all,Ic.mk_el,Ic.card_set]
  · intro a ha
    obtain ⟨x,hx,e⟩ := each_window ha
    exact ⟨⟨x,hx⟩,trivial,e⟩

theorem window_lt (s : x ε i.val.set) : Ic.card (c.window x) < i.val :=
  window_lt_aux s (fun j _ => c.lower_size j)

theorem prior (h : p ε c.L i) (l : i ≤ j) : p ε c.L j := by
  have f := (low_valid h).below j
  have e : pre p j.val = p :=
    (pre_sub _ _).antisymm (by simpa only [low_eq h] using pre_le p (show i.val ≤ j.val from l))
  rwa [e] at f

theorem window_low (v : c.Valid p) (e : p ε c.window x) (s : x ε i.val.set) : p ε c.L i := by
  have f := v.below i
  have b : pre p i.val = p := by
    refine (pre_sub _ _).antisymm fun a ha => ?_
    obtain ⟨j,hj,he⟩ := in_window.mp e _ ha
    obtain ⟨t,_,rfl⟩ := mem_tag.mp he
    exact pr_pre.mpr ⟨ha,early s hj⟩
  rwa [b] at f

end Schedule
end
end Puente.Prepare
