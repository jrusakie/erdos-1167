import Fragmento.Cerrado

/-!
Absoluteness for graph tests. Both coordinates of an edge belong to
any transitive set containing the graph. Every function between two
of its elements belongs to it under the stated closure operations.
-/
namespace Puente.Bounded.Slice.Frame
open Erdos1167.Certificate Erdos1167.FO.Controls
noncomputable section
variable {M : Type} [SetModel M] {Y : M} {f x y z p : El Y} {a b F : M}
local notation "E" => (SetModel.E (M := M))
local notation "R" => (rel Y)

variable (c : Frame Y)
include c

theorem sub : Sub R x y ↔ Sub E x.val y.val :=
  ⟨fun h z hz => h ⟨z,c.trans x.property hz⟩ hz,fun h _ hz => h _ hz⟩

theorem isPair : IsPair R p x y ↔ IsPair E p.val x.val y.val := by
  constructor
  · intro h z
    constructor
    · intro hz
      have l := (h ⟨z,c.trans p.property hz⟩).mp hz
      exact l.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h z
    exact (h z.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

theorem opair : IsOPair R p x y ↔ IsOPair E p.val x.val y.val := by
  constructor
  · rintro ⟨u,v,h,g,l⟩
    exact ⟨_,_,c.isPair.mp h,c.isPair.mp g,c.isPair.mp l⟩
  · intro h
    let u : El Y := ⟨upair x.val x.val,c.pair x.property x.property⟩
    let v : El Y := ⟨upair x.val y.val,c.pair x.property y.property⟩
    refine ⟨u,v,c.isPair.mpr (fun _ => mem_upair),c.isPair.mpr (fun _ => mem_upair),?_⟩
    apply c.isPair.mpr
    rw [Reading.opair.mp h]
    exact fun _ => mem_upair

theorem edge : Edge R f x y ↔ Edge E f.val x.val y.val := by
  constructor
  · rintro ⟨u,hu,w⟩
    exact ⟨_,hu,c.opair.mp w⟩
  · rintro ⟨u,hu,w⟩
    exact ⟨⟨u,c.trans f.property hu⟩,hu,c.opair.mpr w⟩

theorem value (h : Edge E f.val a b) : b ε Y :=
  c.trans (c.trans (c.trans f.property (Reading.edge.mp h)) (mem_upair.mpr (.inr rfl)))
    (mem_upair.mpr (.inr rfl))

theorem graph (h : Internal.Maps E F x.val y.val) : F ε Y := by
  refine c.subset (c.rect x.property y.property) fun z hz => ?_
  obtain ⟨a,b,ha,w⟩ := h.1.1 _ hz
  have hb := h.2 _ _ ha ⟨z,hz,w⟩
  rw [Reading.opair.mp w]
  exact pr_mem ha hb

theorem funOn : FunOn R f x ↔ FunOn E f.val x.val := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun z hz => ?_,fun a ha => ?_⟩
    · obtain ⟨i,j,e,l⟩ := h ⟨z,c.trans f.property hz⟩ hz
      exact ⟨_,_,e,c.opair.mp l⟩
    · obtain ⟨j,l,u⟩ := g ⟨a,c.trans x.property ha⟩ ha
      exact ⟨_,c.edge.mp l,fun b hb => congrArg Subtype.val
        (u ⟨b,c.value hb⟩ (c.edge.mpr hb))⟩
  · rintro ⟨h,g⟩
    refine ⟨fun z hz => ?_,fun i hi => ?_⟩
    · obtain ⟨a,b,ha,w⟩ := h _ hz
      exact ⟨⟨a,c.trans x.property ha⟩,⟨b,c.value (f := f) (a := a) ⟨z.val,hz,w⟩⟩,ha,c.opair.mpr w⟩
    · obtain ⟨b,l,u⟩ := g _ hi
      exact ⟨⟨b,c.value l⟩,c.edge.mpr l,fun j hj => Subtype.ext (u _ (c.edge.mp hj))⟩

theorem maps : Internal.Maps R f x y ↔ Internal.Maps E f.val x.val y.val := by
  refine and_congr c.funOn ⟨?_,?_⟩
  · intro h a b ha e
    exact h ⟨a,c.trans x.property ha⟩ ⟨b,c.value e⟩ ha (c.edge.mpr e)
  · intro h i j hi e
    exact h _ _ hi (c.edge.mp e)

theorem inj : IsInj R f x y ↔ IsInj E f.val x.val y.val := by
  refine and_congr c.maps ⟨?_,?_⟩
  · rintro h a b d ha hb ⟨u,v⟩
    exact congrArg Subtype.val
      (h ⟨a,c.trans x.property ha⟩ ⟨b,c.trans x.property hb⟩ ⟨d,c.value u⟩ ha hb
        ⟨c.edge.mpr u,c.edge.mpr v⟩)
  · rintro h i j k hi hj ⟨u,v⟩
    exact Subtype.ext (h _ _ _ hi hj ⟨c.edge.mp u,c.edge.mp v⟩)

theorem le : Erdos1167.FO.Controls.Le R x y ↔ Erdos1167.FO.Controls.Le E x.val y.val := by
  constructor
  · exact fun ⟨f,h⟩ => ⟨_,c.inj.mp h⟩
  · exact fun ⟨F,u⟩ => ⟨⟨F,c.graph (x := x) (y := y) u.1⟩,c.inj.mpr u⟩

theorem power : IsPow R p x ↔ p.val = pow x.val := by
  constructor
  · intro h
    refine set_ext fun z => ?_
    constructor
    · intro hz
      let i : El Y := ⟨z,c.trans p.property hz⟩
      exact mem_pow.mpr ((c.sub (x := i) (y := x)).mp ((h i).mp hz))
    · intro hz
      let i : El Y := ⟨z,c.subset x.property (mem_pow.mp hz)⟩
      exact (h i).mpr (c.sub.mpr (mem_pow.mp hz))
  · intro h i
    change i.val ε p.val ↔ Sub R i x
    rw [h,mem_pow,c.sub]; rfl

end
end Puente.Bounded.Slice.Frame
