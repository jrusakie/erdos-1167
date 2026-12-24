import Fragmento.Guardia
import Fragmento.Cotas

/-!
The actual lower conditions enter the hereditary support by internal
induction on the active stages. Counting the whole alphabet once
avoids paying a second tower for the ranks of condition codes.
-/
namespace Puente.Prepare.Schedule
open Filter Trace Bounded
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {t : Sky c.k}

structure Short (c : Schedule M) (t : Sky c.k) : Prop where
  full : t.Room c.depth
  positive : 1 ≤ c.depth

namespace Short

theorem W_sub (i : c.J) : incl (c.W i) (c.W c.last) :=
  coords_sub (Ic.subset i.property.2.1) _

theorem W_size (i : c.J) : Ic.card (c.W i) ≤ c.k.tower c.depth := (W_sub i).card

theorem poolSize (i : c.J) (depth_pos : 1 ≤ c.depth) :
    Ic.card (pool (c.L i) (c.W i)) ≤ c.k.tower c.depth :=
  pool_tight c.high.inf depth_pos ((c.lower_size i).trans i.property.2.1) (W_size i)

theorem indexSize (c : Schedule M) (depth_pos : 1 ≤ c.depth) : Ic.mk M c.J ≤ c.k.tower c.depth := by
  have b : Ic.mk M c.J ≤ c.k.succ := by
    refine le_trans (b := Ic.mk M c.k.succ.V) (Ic.mk_le.mpr ?_) (Ic.mk_V _).le
    exact ⟨fun i => ⟨i.val.val,Ic.lt_succ_iff.mpr i.property.2.1⟩,by fun_prop,
      fun i j e => Subtype.ext (Subtype.ext (congrArg (fun x : c.k.succ.V => x.val) e))⟩
  have l := b.trans (Ic.succ_le.mpr (Ic.lt_exp _))
  have g : c.k.exp = c.k.tower 1 := by rw [Ic.tower_succ _ 0,Ic.tower_zero]
  exact (l.trans_eq g).trans (c.k.tower_mono (by omega))

theorem alphabetSize (c : Schedule M) (depth_pos : 1 ≤ c.depth) :
    Ic.card (sUn (img (c.alphabet c.L))) ≤ c.k.tower c.depth := by
  have a : Df M (c.alphabet c.L) := by fun_prop
  refine Ic.covered (Ic.tower_hi c.high.inf _) (p := fun _ => True) (by fun_prop) a
    (num_all.trans_le (indexSize c depth_pos)) (fun i _ => card_tag.trans (poolSize i depth_pos)) ?_
  intro z hz
  obtain ⟨y,hy,hz⟩ := mem_sUn.mp hz
  obtain ⟨i,rfl⟩ := (mem_img a).mp hy
  exact ⟨i,trivial,hz⟩

theorem length (p : c.Cond) : Ic.card p.val < c.k := by
  have g : Ic.card (pre p.val c.last.val) < c.k := p.property.span c.last
  have m : Ic.card (row p.val c.last.val) < c.k := p.property.width c.last
  exact (congrArg Ic.card p.property.last.split).trans_lt
    (c.high.un_lt g (card_tag.trans_lt m))

theorem poset_size_tight (c : Schedule M) (depth_pos : 1 ≤ c.depth) :
    Ic.card c.poset ≤ c.k.tower c.depth := by
  obtain ⟨n,l⟩ : ∃ n, c.depth = n+1 := ⟨c.depth-1,by omega⟩
  have v := alphabetSize c depth_pos
  rw [l,Ic.tower_succ] at v ⊢
  rw [← Ic.mk_el]
  exact subsets_size (Ic.tower_hi c.high.inf n) (c.k.tower_ge _) v
    (f := fun x : El c.poset => x.val) (by fun_prop) Subtype.val_injective
    (fun x => mem_pow.mp (c.bounded (c.mem.mp x.property)))
    (fun x => (length (⟨x.val,c.mem.mp x.property⟩ : c.Cond)).le)

variable (h : Short c t)
include h

theorem upper : c.k.set ε t.Y := h.full.top

theorem coordinates : c.W c.last ε t.Y := h.full.coords c.depth le_rfl

theorem tags (i : c.J) (a : c.L i ε t.Y) : incl (c.alphabet c.L i) t.Y := by
  have p := h.full.pool_mem h.positive h.upper c.high a (h.full.subset h.coordinates (W_sub i))
    ((c.lower_size i).trans i.property.2.1) (W_size i)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_tag.mp hx
  exact h.full.pr (h.full.ordinal (i.property.2.1.trans (c.k.tower_ge _))) (t.trans p hv)

theorem lower (i : c.J) : c.L i ε t.Y := by
  refine (IWO.wo (M := M) (α := c.J)).ind (p := fun j => c.L j ε t.Y) (by fun_prop) ?_ i
  intro j ih
  have le := j.property.2.1.trans (c.k.tower_ge c.depth)
  refine h.full.H.close h.full.inf ?_ ((c.lower_size j).trans le)
  intro p hp
  obtain ⟨r,l⟩ := c.lower.mp hp
  refine h.full.H.close h.full.inf ?_ (l.le.trans le)
  intro a ha
  obtain ⟨u,v,e⟩ := c.letter r ha
  exact h.tags u (ih _ v) _ e

theorem alphabet : sUn (img (c.alphabet c.L)) ε t.Y := by
  refine h.full.H.close h.full.inf ?_ (alphabetSize c h.positive)
  intro a ha
  obtain ⟨y,hy,hz⟩ := mem_sUn.mp ha
  obtain ⟨i,rfl⟩ := (mem_img (by fun_prop : Df M (c.alphabet c.L))).mp hy
  exact h.tags i (h.lower i) _ hz

theorem book : incl (c.book c.L) t.Y := h.full.subsets h.alphabet

theorem poset : c.poset ε t.Y :=
  h.full.H.close h.full.inf (fun p e => h.book p (c.bounded (c.mem.mp e)))
    (poset_size_tight c h.positive)

theorem poolTop : pool (c.L c.last) (c.W c.last) ε t.Y :=
  h.full.pool_mem h.positive h.upper c.high (h.lower _) h.coordinates (c.lower_size _) le_rfl

theorem powTop : incl (pow (pool (c.L c.last) (c.W c.last))) t.Y := h.full.subsets h.poolTop

end Short
end
end Puente.Prepare.Schedule
