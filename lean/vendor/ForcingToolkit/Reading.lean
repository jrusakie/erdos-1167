import ForcingToolkit.Sentence

/-!
# Reading formulas in `ZFSet`

In the structure `(ZFSet, ∈)` the formulas `isOmega` and `injects` say what they should say, in terms of genuine functions between the types of members.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula ZFUniverse
set_option linter.unusedSectionVars false

namespace Erdos1176.Sent

universe u

noncomputable section

/-- `ω` as a set. -/
def om : ZFSet.{u} := Ordinal.omega0.toZFSet

section formulas
variable {n : ℕ} (v : Fin n → ZFSet.{u})

@[simp] theorem realize_inductive' (z : Fin n) :
    Realize E.{u} v (inductive' z) ↔ ∅ ∈ v z ∧ ∀ y ∈ v z, insert y y ∈ v z := by
  simp [inductive', Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem om_inductive : ∅ ∈ om.{u} ∧ ∀ y ∈ om.{u}, insert y y ∈ om.{u} := by
  refine ⟨Ordinal.mem_toZFSet_iff.mpr ⟨0, Ordinal.omega0_pos, Ordinal.toZFSet_zero⟩, fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  rw [← Ordinal.toZFSet_add_one]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.isSuccLimit_omega0.succ_lt ha)

theorem om_subset {z : ZFSet.{u}} (h0 : ∅ ∈ z) (hs : ∀ y ∈ z, insert y y ∈ z) : om ⊆ z := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha
  clear ha hy
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]
    exact hs _ ih

@[simp] theorem realize_isOmega (w : Fin n) : Realize E.{u} v (isOmega w) ↔ v w = om := by
  have : Realize E.{u} v (isOmega w) ↔ (∅ ∈ v w ∧ ∀ y ∈ v w, insert y y ∈ v w) ∧
      ∀ z : ZFSet.{u}, (∅ ∈ z ∧ ∀ y ∈ z, insert y y ∈ z) → v w ⊆ z := by
    simp [isOmega, Realize, Fin.snoc, Fin.castLT]
  rw [this]
  constructor
  · rintro ⟨h, hmin⟩
    exact ZFSet.ext fun x => ⟨fun hx => hmin om om_inductive hx, fun hx => om_subset h.1 h.2 hx⟩
  · intro h
    rw [h]
    exact ⟨om_inductive, fun z hz => om_subset hz.1 hz.2⟩

/-! ## Set functions and functions -/

/-- The graph of a function between the types of members. -/
def gr {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.{u} := ZFSet.range (fun x : X => ZFSet.pair x.1 (g x).1)

theorem pair_mem_gr {X Y : ZFSet.{u}} (g : X → Y) (x y : ZFSet.{u}) :
    ZFSet.pair x y ∈ gr g ↔ ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y := by
  rw [gr, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨x', hx'⟩, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem isFunc_gr {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.IsFunc X Y (gr g) := by
  constructor
  · intro p hp
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hp
    exact ZFSet.pair_mem_prod.mpr ⟨x.2, (g x).2⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, (pair_mem_gr g _ _).mpr ⟨hx, rfl⟩, fun y hy => ?_⟩
    obtain ⟨_, rfl⟩ := (pair_mem_gr g _ _).mp hy
    rfl

theorem exists_fun {X Y f : ZFSet.{u}} (h : ZFSet.IsFunc X Y f) :
    ∃ g : X → Y, ∀ x y, ZFSet.pair x y ∈ f ↔ ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y := by
  choose g hg using fun x : X => (h.2 x.1 x.2).exists
  refine ⟨fun x => ⟨g x, (ZFSet.pair_mem_prod.mp (h.1 (hg x))).2⟩, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · have hx := (ZFSet.pair_mem_prod.mp (h.1 hp)).1
    exact ⟨hx, (h.2 x hx).unique (hg ⟨x, hx⟩) hp⟩
  · rintro ⟨hx, rfl⟩
    exact hg ⟨x, hx⟩

theorem ex_isFunc {X Y : ZFSet.{u}} (Φ : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop) :
    (∃ f, ZFSet.IsFunc X Y f ∧ Φ (fun x y => ZFSet.pair x y ∈ f)) ↔
      ∃ g : X → Y, Φ (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨g, hg⟩ := exists_fun hf
    refine ⟨g, ?_⟩
    have : (fun x y => ZFSet.pair x y ∈ f) = (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
      funext x y; exact propext (hg x y)
    rwa [this] at h
  · rintro ⟨g, h⟩
    refine ⟨gr g, isFunc_gr g, ?_⟩
    have : (fun x y => ZFSet.pair x y ∈ gr g) = (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
      funext x y; exact propext (pair_mem_gr g x y)
    rwa [this]

theorem all_isFunc {X Y : ZFSet.{u}} (Φ : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop) :
    (∀ f, ZFSet.IsFunc X Y f → Φ (fun x y => ZFSet.pair x y ∈ f)) ↔
      ∀ g : X → Y, Φ (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
  have := (ex_isFunc (X := X) (Y := Y) (fun r => ¬ Φ r)).not
  push Not at this
  exact this

theorem realize_injects (a b : Fin n) : Realize E.{u} v (injects a b) ↔ Nonempty (v a ↪ v b) := by
  have h1 : Realize E.{u} v (injects a b) ↔ ∃ f, ZFSet.IsFunc (v a) (v b) f ∧
      ∀ x ∈ v a, ∀ y ∈ v a, ∀ z, ZFSet.pair x z ∈ f → ZFSet.pair y z ∈ f → x = y := by
    simp only [injects, injection, realize_rename, Realize, realize_mapsTo, realize_edge]
    simp [Fin.snoc, Fin.castPred, Fin.castLT, E]
    exact exists_congr fun f => and_congr_right fun _ =>
      ⟨fun h x hx y hy z => h x y z hx hy, fun h x y z hx hy => h x hx y hy z⟩
  rw [h1, ex_isFunc (fun r => ∀ x ∈ v a, ∀ y ∈ v a, ∀ z, r x z → r y z → x = y)]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, fun x y h => Subtype.ext (hg x.1 x.2 y.1 y.2 (g x).1 ⟨x.2, rfl⟩ ⟨y.2, by rw [h]⟩)⟩
  · rintro ⟨g⟩
    refine ⟨g, fun x hx y hy z => ?_⟩
    rintro ⟨_, h1⟩ ⟨_, h2⟩
    exact congrArg Subtype.val (g.injective (Subtype.ext (h1.trans h2.symm)))

theorem mk_toZFSet (o : Ordinal.{u}) : Cardinal.mk o.toZFSet = Cardinal.lift.{u + 1} o.card := by
  rw [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet]

end formulas

end

end Erdos1176.Sent
