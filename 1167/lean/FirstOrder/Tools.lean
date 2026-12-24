import FirstOrder.Forced
import ForcingToolkit.Choice
import Transfer.Main

/-!
# Names for subsets and functions

`PName P S` is the kind of names that the statements of `Transfer/` are about: names of single elements of a set `S` of the ground model. This file connects them with the names of `sys P`.
A set `X` of the ground model is represented by an injective map `c : X → ZFSet`.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176 Erdos1176.Force Erdos1176.Force.Fn Erdos1176.Force.Tk
open Function Set
set_option linter.unusedSectionVars false

namespace Erdos1167.FO
universe u
variable {P : Type u} [PartialOrder P] [OrderTop P] {X S : Type u}

noncomputable section

local notation:50 x " ∈[" p "] " y:51 => ForcingQuotient.AtomicData.MemF (SymmetricSystem.atomic (sys _)) p x y
local notation:50 x " ≈[" p "] " y:51 => ForcingQuotient.AtomicData.EqF (SymmetricSystem.atomic (sys _)) p x y

/-! ## Sets of the ground model -/

/-- The set that represents `A ⊆ X`. -/
def img (c : X → ZFSet.{u}) (A : Set X) : ZFSet.{u} := ZFSet.range fun x : A => c x.1

theorem mem_img {c : X → ZFSet.{u}} {A : Set X} {z : ZFSet.{u}} : z ∈ img c A ↔ ∃ x ∈ A, c x = z := by
  unfold img
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem coe_mem_img {c : X → ZFSet.{u}} (hc : Injective c) {A : Set X} {x : X} : c x ∈ img c A ↔ x ∈ A := by
  rw [mem_img]
  exact ⟨fun ⟨y, hy, h⟩ => hc h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem img_injective {c : X → ZFSet.{u}} (hc : Injective c) : Injective (img c) := fun A B h => by
  ext x
  rw [← coe_mem_img hc, h, coe_mem_img hc]

theorem memF_img {c : X → ZFSet.{u}} {A : Set X} {p : P} {ν : (sys P).Name} :
    ν ∈[p] chk (img c A) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ x ∈ A, ν ≈[r] chk (c x) := by
  constructor
  · intro h q hq
    obtain ⟨r, hr, y, hy, he⟩ := ((sys P).mem_check _ ν p).mp h q hq
    obtain ⟨x, hx, rfl⟩ := mem_img.1 hy
    exact ⟨r, hr, x, hx, he⟩
  · intro h
    refine ((sys P).mem_check _ ν p).mpr fun q hq => ?_
    obtain ⟨r, hr, x, hx, he⟩ := h q hq
    exact ⟨r, hr, c x, mem_img.2 ⟨x, hx, rfl⟩, he⟩

theorem subsetF_img {c : X → ZFSet.{u}} {A B : Set X} (h : A ⊆ B) (p : P) : (sys P).SubsetF p (chk (img c A)) (chk (img c B)) :=
  fun _ _ _ hν => memF_img.2 fun q' hq' => by
    obtain ⟨r, hr, x, hx, he⟩ := memF_img.1 hν q' hq'
    exact ⟨r, hr, x, h hx, he⟩

theorem subsetF_chk {a b : ZFSet.{u}} (h : a ⊆ b) (p : P) : (sys P).SubsetF p (chk a) (chk b) :=
  fun ν q _ hν => ((sys P).mem_check b ν q).mpr fun q' hq' => by
    obtain ⟨r, hr, y, hy, he⟩ := ((sys P).mem_check a ν q).mp hν q' hq'
    exact ⟨r, hr, y, h hy, he⟩

theorem app_of_dense {p : P} {f x y : (sys P).Name} (h : ∀ q ≤ p, ∃ r ≤ q, App r f x y) : App p f x y :=
  (app_iff_mem_opair p f x y).2 (memF_of_dense fun q hq => by
    obtain ⟨r, hr, h1⟩ := h q hq
    exact ⟨r, hr, (app_iff_mem_opair r f x y).1 h1⟩)

theorem subsetF_trans {p : P} {a b c : (sys P).Name} (h : (sys P).SubsetF p a b) (h' : (sys P).SubsetF p b c) : (sys P).SubsetF p a c :=
  fun ν q hq hν => h' ν q hq (h ν q hq hν)

/-! ## Injections -/

namespace Inj
variable {p q : P} {f a b x y z : (sys P).Name}

theorem mono (h : Inj p f a b) (hq : q ≤ p) : Inj q f a b := (sys P).atomic.forceFormula_mono hq h

theorem value (h : Inj p f a b) (hq : q ≤ p) (hx : x ∈[q] a) (hxy : App q f x y) : y ∈[q] b := mapsTo_value (injection_mapsTo h) hq hx hxy

theorem total (h : Inj p f a b) (hq : q ≤ p) (hx : x ∈[q] a) : ∃ r ≤ q, ∃ y : (sys P).Name, y ∈[r] b ∧ App r f x y :=
  mapsTo_total (injection_mapsTo h) hq hx q le_rfl

theorem one (h : Inj p f a b) (hq : q ≤ p) (hx : x ∈[q] a) (hy : y ∈[q] a) (hxz : App q f x z) (hyz : App q f y z) : x ≈[q] y :=
  injection_one h hq hx hy hxz hyz

theorem unique (h : Inj p f a b) (hq : q ≤ p) (hx : x ∈[q] a) (hy : App q f x y) (hz : App q f x z) : y ≈[q] z :=
  eqF_of_dense fun r hr => by
    obtain ⟨s, hs, w, -, hw⟩ := functionOn_total ![f, a] p 0 1 (mapsTo_function (injection_mapsTo h)) x hq hx r hr
    exact ⟨s, hs, (sys P).atomic.eq_trans (hw y s le_rfl (app_mono (hs.trans hr) hy)) ((sys P).atomic.eq_symm (hw z s le_rfl (app_mono (hs.trans hr) hz)))⟩

/-- An injection whose domain or codomain is replaced by an equal set. -/
theorem congr {a' b' : (sys P).Name} (h : Inj p f a b) (ha : a ≈[p] a') (hb : b ≈[p] b') : Inj p f a' b' := by
  refine ((sys P).atomic.forceFormula_tuple_congr _ ![f, a, b] ![f, a', b'] p fun i => ?_).1 h
  fin_cases i
  · exact (sys P).atomic.eq_refl _ _
  · exact ha
  · exact hb

end Inj

theorem memF_natN {n : ℕ} {ν : (sys P).Name} {p : P} : ν ∈[p] natN n ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i < n, ν ≈[r] natN i := by
  unfold natN
  rw [memF_ordN]
  refine forall₂_congr fun q _ => exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨k, by exact_mod_cast ha, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, by exact_mod_cast hi, he⟩

theorem natN_mem {i n : ℕ} (h : i < n) (p : P) : natN i ∈[p] natN n := memF_natN.2 fun q _ => ⟨q, le_rfl, i, h, (sys P).atomic.eq_refl _ _⟩

theorem natN_eq {i n : ℕ} {p : P} (h : natN i ≈[p] natN n) : i = n := by exact_mod_cast eqF_ordN_iff.1 h

/-- The values of an injection from a natural number into a set of the ground model are decided by densely many conditions. -/
theorem Inj.exists_values [Nonempty X] {c : X → ZFSet.{u}} {A : Set X} {p : P} {f Y : (sys P).Name} {n : ℕ} (hf : Inj p f (natN n) Y)
    (hY : (sys P).SubsetF p Y (chk (img c A))) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ x : ℕ → X, (∀ i < n, x i ∈ A ∧ App r f (natN i) (chk (c (x i)))) ∧ ∀ i < n, ∀ j < n, x i = x j → i = j := by
  have key : ∀ m ≤ n, ∀ q ≤ p, ∃ r ≤ q, ∃ x : ℕ → X, ∀ i < m, x i ∈ A ∧ App r f (natN i) (chk (c (x i))) := by
    intro m
    induction m with
    | zero => exact fun _ q _ => ⟨q, le_rfl, fun _ => Classical.arbitrary X, fun i hi => absurd hi i.not_lt_zero⟩
    | succ m ih =>
      intro hm q hq
      obtain ⟨r, hr, x, hx⟩ := ih (Nat.le_of_succ_le hm) q hq
      obtain ⟨r₁, hr₁, y, hy, hfy⟩ := hf.total (hr.trans hq) (natN_mem hm r)
      obtain ⟨r₂, hr₂, z, hz, he⟩ := memF_img.1 (hY y r₁ (hr₁.trans (hr.trans hq)) hy) r₁ le_rfl
      refine ⟨r₂, hr₂.trans (hr₁.trans hr), update x m z, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [update_of_ne h.ne]
        exact ⟨(hx i h).1, app_mono (hr₂.trans hr₁) (hx i h).2⟩
      · rw [update_self]
        exact ⟨hz, (app_congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_refl _ _) he).1 (app_mono hr₂ hfy)⟩
  intro q hq
  obtain ⟨r, hr, x, hx⟩ := key n le_rfl q hq
  refine ⟨r, hr, x, hx, fun i hi j hj h => ?_⟩
  exact natN_eq (hf.one (hr.trans hq) (natN_mem hi r) (natN_mem hj r) (hx i hi).2 (h ▸ (hx j hj).2))

/-- **Finite subsets.** A subset of a set of the ground model that has `n` elements belongs to the ground model. -/
theorem SizeF.exists_finset [Nonempty X] {c : X → ZFSet.{u}} {A : Set X} {p : P} {s : (sys P).Name} {n : ℕ} (hn : SizeF p (natN n) s)
    (hs : (sys P).SubsetF p s (chk (img c A))) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ t : Finset X, t.card = n ∧ (t : Set X) ⊆ A ∧ s ≈[r] chk (img c (t : Set X)) := by
  classical
  intro q hq
  obtain ⟨r, hr, f, hf, honto⟩ := hn q hq
  obtain ⟨r₁, hr₁, x, hx, hinj⟩ := hf.exists_values ((sys P).subset_mono (hr.trans hq) hs) r le_rfl
  refine ⟨r₁, hr₁.trans hr, (Finset.range n).image x, ?_, ?_, (sys P).eq_of_same_members fun ν q' hq' => ⟨fun h => memF_img.2 fun q'' hq'' => ?_, fun h => ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => hinj i (by simpa using hi) j (by simpa using hj) h
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact (hx i (by simpa using hi)).1
  · obtain ⟨r₂, hr₂, k, hk, hfk⟩ := honto ν q' (hq'.trans hr₁) h q'' hq''
    obtain ⟨r₃, hr₃, i, hi, he⟩ := memF_natN.1 hk r₂ le_rfl
    have h3 : r₃ ≤ r₁ := hr₃.trans (hr₂.trans (hq''.trans hq'))
    refine ⟨r₃, hr₃.trans hr₂, x i, by simpa using ⟨i, hi, rfl⟩, ?_⟩
    exact hf.unique (h3.trans hr₁) (natN_mem hi r₃) ((app_congr ((sys P).atomic.eq_refl _ _) he ((sys P).atomic.eq_refl _ _)).1 (app_mono hr₃ hfk)) (app_mono h3 (hx i hi).2)
  · refine memF_of_dense fun q'' hq'' => ?_
    obtain ⟨r₂, hr₂, z, hz, he⟩ := memF_img.1 h q'' hq''
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    have hi : i < n := by simpa using hi
    have h3 : r₂ ≤ r₁ := hr₂.trans (hq''.trans hq')
    exact ⟨r₂, hr₂, (memF_congr_left he).2 (hf.value (h3.trans hr₁) (natN_mem hi r₂) (app_mono h3 (hx i hi).2))⟩

/-- A finite set of the ground model has the same number of elements in the extension. -/
theorem exists_inj_finset {c : X → ZFSet.{u}} (hc : Injective c) (t : Finset X) {A : Set X} (hA : (t : Set X) ⊆ A) (p : P) :
    ∃ f : (sys P).Name, Inj p f (natN t.card) (chk (img c A)) ∧ (∀ z ∈ t, ∃ i < t.card, ∀ q : P, App q f (natN i) (chk (c z))) ∧
      ∀ (q : P) (x y : (sys P).Name), App q f x y → ∀ q' ≤ q, ∃ r ≤ q', ∃ z ∈ t, y ≈[r] chk (c z) := by
  classical
  let e := t.equivFin
  let N : ZFSet.{u} := ((t.card : ℕ) : Ordinal.{u}).toZFSet
  let g : ZFSet.{u} → ZFSet.{u} := fun z => if h : ∃ i : Fin t.card, ((i : ℕ) : Ordinal.{u}).toZFSet = z then c (e.symm h.choose).1 else ∅
  have hg : ∀ i : Fin t.card, g ((i : ℕ) : Ordinal.{u}).toZFSet = c (e.symm i).1 := by
    intro i
    have h : ∃ j : Fin t.card, ((j : ℕ) : Ordinal.{u}).toZFSet = ((i : ℕ) : Ordinal.{u}).toZFSet := ⟨i, rfl⟩
    have h2 : h.choose = i := Fin.ext (by exact_mod_cast Ordinal.toZFSet_injective h.choose_spec)
    simp only [g, dite_eq_left h, h2]
  have hN : ∀ z ∈ N, ∃ i : Fin t.card, ((i : ℕ) : Ordinal.{u}).toZFSet = z := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 _))
    exact ⟨⟨k, by exact_mod_cast ha⟩, rfl⟩
  have hN' : ∀ i : Fin t.card, ((i : ℕ) : Ordinal.{u}).toZFSet ∈ N := fun i => Ordinal.mem_toZFSet_iff.2 ⟨_, by exact_mod_cast i.2, rfl⟩
  refine ⟨gGraph N g, forces_injection_gGraph ?_ ?_ p, fun z hz => ⟨e ⟨z, hz⟩, (e ⟨z, hz⟩).2, fun q => ?_⟩, fun q x y h q' hq' => ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := hN a ha
    rw [hg]
    exact mem_img.2 ⟨_, hA (e.symm i).2, rfl⟩
  · intro a ha a' ha' h
    obtain ⟨i, rfl⟩ := hN a ha
    obtain ⟨i', rfl⟩ := hN a' ha'
    rw [hg, hg] at h
    rw [e.symm.injective (Subtype.ext (hc h))]
  · refine app_gGraph.2 fun q' _ => ⟨q', le_rfl, _, hN' (e ⟨z, hz⟩), (sys P).atomic.eq_refl _ _, ?_⟩
    rw [hg, e.symm_apply_apply]
    exact (sys P).atomic.eq_refl _ _
  · obtain ⟨r, hr, a, ha, -, h2⟩ := app_gGraph.1 h q' hq'
    obtain ⟨i, rfl⟩ := hN a ha
    rw [hg] at h2
    exact ⟨r, hr, _, (e.symm i).2, h2⟩

theorem sizeF_img {c : X → ZFSet.{u}} (hc : Injective c) (t : Finset X) (p : P) : SizeF p (natN t.card) (chk (img c (t : Set X))) := by
  intro q _
  obtain ⟨f, h1, h2, -⟩ := exists_inj_finset hc t subset_rfl q
  refine ⟨q, le_rfl, f, h1, fun y r _ hy q' hq' => ?_⟩
  obtain ⟨r', hr', z, hz, he⟩ := memF_img.1 hy q' hq'
  obtain ⟨i, hi, h3⟩ := h2 z hz
  exact ⟨r', hr', natN i, natN_mem hi _, (app_congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_refl _ _) he).2 (h3 r')⟩

/-! ## Functions of the extension -/

/-- The function that is given by a family of names. -/
def graph (cX : X → ZFSet.{u}) (cS : S → ZFSet.{u}) (c : X → PName P S) : (sys P).Name :=
  coll (fun z : ULift.{u + 1} (X × S) => opair (chk (cX z.down.1)) (chk (cS z.down.2))) fun z r => (c z.down.1).forces r z.down.2

variable {cX : X → ZFSet.{u}} {cS : S → ZFSet.{u}} {c : X → PName P S}

theorem memF_graph {p : P} {ν : (sys P).Name} :
    ν ∈[p] graph cX cS c ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ x s, (c x).forces r s ∧ ν ≈[r] opair (chk (cX x)) (chk (cS s)) := by
  unfold graph
  rw [mem_coll_of_down _ _ fun z _ _ h hq => (c z.down.1).mono hq h]
  refine forall₂_congr fun q _ => exists_congr fun r => and_congr_right fun _ => ?_
  exact ⟨fun ⟨z, h⟩ => ⟨z.down.1, z.down.2, h⟩, fun ⟨x, s, h⟩ => ⟨⟨x, s⟩, h⟩⟩

theorem app_graph {p : P} {a b : (sys P).Name} :
    App p (graph cX cS c) a b ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ x s, (c x).forces r s ∧ a ≈[r] chk (cX x) ∧ b ≈[r] chk (cS s) := by
  rw [app_iff_mem_opair, memF_graph]
  simp only [eq_opair_iff]

theorem app_graph_of_val {p : P} {x : X} {s : S} (h : (c x).Val p s) : App p (graph cX cS c) (chk (cX x)) (chk (cS s)) :=
  app_graph.2 fun q hq => by
    obtain ⟨r, hr, h1⟩ := PName.exists_forces (h.mono hq)
    exact ⟨r, hr, x, s, h1, (sys P).atomic.eq_refl _ _, (sys P).atomic.eq_refl _ _⟩

theorem app_graph_iff (hX : Injective cX) (hS : Injective cS) {p : P} {x : X} {s : S} :
    App p (graph cX cS c) (chk (cX x)) (chk (cS s)) ↔ (c x).Val p s := by
  rw [app_graph]
  constructor
  · intro h q hq s' hs'
    obtain ⟨r, hr, x₁, s₁, h1, h2, h3⟩ := h q hq
    obtain rfl := hX (chk_eq_of_eqF _ _ _ h2)
    obtain rfl := hS (chk_eq_of_eqF _ _ _ h3)
    exact (c x).func ((c x).mono hr hs') h1
  · exact fun h => app_graph.1 (app_graph_of_val h)

/-- The value at `x` is `s` as soon as a condition decides it. -/
theorem app_graph_eq (hX : Injective cX) {p : P} {x : X} {s : S} (h : (c x).Val p s) {b : (sys P).Name} (hb : App p (graph cX cS c) (chk (cX x)) b) : b ≈[p] chk (cS s) :=
  eqF_of_dense fun q hq => by
    obtain ⟨r, hr, x₁, s₁, h1, h2, h3⟩ := app_graph.1 hb q hq
    obtain rfl := hX (chk_eq_of_eqF _ _ _ h2)
    exact ⟨r, hr, h r (hr.trans hq) s₁ h1 ▸ h3⟩

/-- **The colouring that is given by a family of names.** -/
theorem colF_graph [Nonempty X] {cX : X → ZFSet.{u}} (hX : Injective cX) (hS : Injective cS) (c : Finset X → PName P S) (n : ℕ) (p : P) :
    ColF p (graph (fun t : Finset X => img cX (t : Set X)) cS c) (chk (img cX univ)) (natN n) (chk (img cS univ)) := by
  have hc : Injective fun t : Finset X => img cX (t : Set X) := (img_injective hX).comp Finset.coe_injective
  rintro s q - ⟨h1, h2⟩ q' hq'
  obtain ⟨r, hr, t, -, -, ht⟩ := h2.exists_finset h1 q' hq'
  obtain ⟨r₁, hr₁, v, hv⟩ := (c t).dense r
  have ht := (sys P).atomic.eq_mono hr₁ ht
  have hv : (c t).Val r₁ v := PName.val_of_forces hv
  refine ⟨r₁, hr₁.trans hr, chk (cS v), memF_chk_iff.2 (mem_img.2 ⟨v, mem_univ v, rfl⟩), fun j => ⟨fun r' hr' h => ?_, fun r' hr' h => ?_⟩⟩
  · refine app_graph_eq hc (hv.mono hr') (cX := fun t : Finset X => img cX (t : Set X)) ?_
    exact (app_congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_mono hr' ht) ((sys P).atomic.eq_refl _ _)).1 h
  · refine (app_congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_mono hr' ht) h).2 ?_
    exact (app_graph_iff (cX := fun t : Finset X => img cX (t : Set X)) hc hS).2 (hv.mono hr')

/-- The function that is given by a family of names is a function on `X`. -/
theorem funF_graph (hX : Injective cX) (c : X → PName P S) (p : P) : FunF p (graph cX cS c) (chk (img cX univ)) := by
  refine funF_intro (fun z q _ hz r hr => ?_) (fun x q _ hx r hr => ?_)
  · obtain ⟨s, hs, x, v, -, he⟩ := memF_graph.1 hz r hr
    exact ⟨s, hs, chk (cX x), chk (cS v), memF_chk_iff.2 (mem_img.2 ⟨x, mem_univ x, rfl⟩), he⟩
  · obtain ⟨s, hs, x', -, he⟩ := memF_img.1 hx r hr
    obtain ⟨s₁, hs₁, v, hv⟩ := (c x').dense s
    have he := (sys P).atomic.eq_mono hs₁ he
    have hv : (c x').Val s₁ v := PName.val_of_forces hv
    refine ⟨s₁, hs₁.trans hs, chk (cS v), (app_congr ((sys P).atomic.eq_refl _ _) he ((sys P).atomic.eq_refl _ _)).2 (app_graph_of_val hv), fun y' t ht hy' => ?_⟩
    exact app_graph_eq hX (hv.mono ht) ((app_congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_mono ht he) ((sys P).atomic.eq_refl _ _)).1 hy')

/-- The function that is given by a family of names is an injection if the values are different. -/
theorem inj_graph (hX : Injective cX) (hS : Injective cS) {p : P} {Y : (sys P).Name} (hY : ∀ x, ∀ r ≤ p, ∀ s, (c x).forces r s → chk (cS s) ∈[r] Y)
    (hinj : ∀ x x', ∀ r ≤ p, ∀ s, (c x).forces r s → (c x').forces r s → x = x') : Inj p (graph cX cS c) (chk (img cX univ)) Y := by
  unfold Inj
  rw [forces_injection, forces_mapsTo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨⟨(forces_functionOn_iff _ _ 0 1).mpr ?_, ?_⟩, ?_⟩
  · exact funF_graph hX c p
  · intro x y q hq _ r hr hxy
    refine memF_of_dense fun s hs => ?_
    obtain ⟨t, ht, x', v, hv, -, h2⟩ := app_graph.1 hxy s hs
    exact ⟨t, ht, (memF_congr_left h2).2 (hY x' t (ht.trans (hs.trans (hr.trans hq))) v hv)⟩
  · intro x y z q hq _ r hr _ s hs hxyz
    refine eqF_of_dense fun t ht => ?_
    obtain ⟨t₁, ht₁, x', v, hv, hx, hz⟩ := app_graph.1 hxyz.1 t ht
    obtain ⟨t₂, ht₂, y', w, hw, hy, hz'⟩ := app_graph.1 (app_mono (ht₁.trans ht) hxyz.2) t₁ le_rfl
    obtain rfl := hS (chk_eq_of_eqF _ _ _ ((sys P).atomic.eq_trans ((sys P).atomic.eq_symm hz') ((sys P).atomic.eq_mono ht₂ hz)))
    obtain rfl := hinj x' y' t₂ (ht₂.trans (ht₁.trans (ht.trans (hs.trans (hr.trans hq))))) w ((c x').mono ht₂ hv) hw
    exact ⟨t₂, ht₂.trans ht₁, (sys P).atomic.eq_trans ((sys P).atomic.eq_mono ht₂ hx) ((sys P).atomic.eq_symm hy)⟩

/-! ## Existence of families of names -/

/-- A relation that is functional below `p₀` is part of a family of names. The default value is `s₀`. -/
theorem exists_family {J : Type u} (p₀ : P) (s₀ : S) (D : J → P → S → Prop) (hm : ∀ j, ∀ q ≤ p₀, ∀ r ≤ q, ∀ s, D j q s → D j r s)
    (hf : ∀ j, ∀ q ≤ p₀, ∀ s s', D j q s → D j q s' → s = s') : ∃ c : J → PName P S, ∀ j, ∀ q ≤ p₀, ∀ s, D j q s → (c j).forces q s := by
  refine ⟨fun j =>
    { forces := fun q s => (q ≤ p₀ ∧ D j q s) ∨ ((∀ r ≤ q, ∀ s', ¬ (r ≤ p₀ ∧ D j r s')) ∧ s = s₀)
      mono := ?_
      func := ?_
      dense := ?_ }, fun j q hq s h => Or.inl ⟨hq, h⟩⟩
  · rintro p q s hq (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hq.trans h1, hm j p h1 q hq s h2⟩
    · exact Or.inr ⟨fun r hr => h1 r (hr.trans hq), h2⟩
  · rintro p s s' (⟨h1, h2⟩ | ⟨h1, rfl⟩) (⟨h1', h2'⟩ | ⟨h1', rfl⟩)
    · exact hf j p h1 s s' h2 h2'
    · exact absurd ⟨h1, h2⟩ (h1' p le_rfl s)
    · exact absurd ⟨h1', h2'⟩ (h1 p le_rfl s')
    · rfl
  · intro p
    by_cases h : ∃ r ≤ p, ∃ s, r ≤ p₀ ∧ D j r s
    · obtain ⟨r, hr, s, h⟩ := h
      exact ⟨r, hr, s, Or.inl h⟩
    · exact ⟨p, le_rfl, s₀, Or.inr ⟨fun r hr s' h' => h ⟨r, hr, s', h'⟩, rfl⟩⟩

/-- The maximum principle for names of elements of a set of the ground model. -/
theorem exists_name {p₀ : P} {Φ : P → S → Prop} (hm : ∀ q ≤ p₀, ∀ r ≤ q, ∀ s, Φ q s → Φ r s) (hd : ∀ q ≤ p₀, ∃ r ≤ q, ∃ s, Φ r s) :
    ∃ c : PName P S, ∀ q ≤ p₀, ∀ s, c.forces q s → Φ q s := by
  classical
  obtain ⟨Q, hQ, hanti, hpre⟩ := ChoiceProof.maximal_antichain {q : P | q ≤ p₀ ∧ ∃ s, Φ q s}
  obtain ⟨-, -, s₀, -⟩ := hd p₀ le_rfl
  have : Nonempty S := ⟨s₀⟩
  choose! f hf using fun q (hq : q ∈ Q) => (hQ hq).2
  refine ⟨
    { forces := fun q s => (∃ a ∈ Q, q ≤ a ∧ s = f a) ∨ ((∀ a ∈ Q, ∀ r ≤ q, ¬ r ≤ a) ∧ s = s₀)
      mono := ?_
      func := ?_
      dense := ?_ }, ?_⟩
  · rintro p q s hq (⟨a, ha, h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨a, ha, hq.trans h1, h2⟩
    · exact Or.inr ⟨fun a ha r hr => h1 a ha r (hr.trans hq), h2⟩
  · rintro p s s' (⟨a, ha, h1, rfl⟩ | ⟨h1, rfl⟩) (⟨a', ha', h1', rfl⟩ | ⟨h1', rfl⟩)
    · rw [hanti a ha a' ha' p h1 h1']
    · exact absurd h1 (h1' a ha p le_rfl)
    · exact absurd h1' (h1 a' ha' p le_rfl)
    · rfl
  · intro p
    by_cases h : ∃ a ∈ Q, ∃ r ≤ p, r ≤ a
    · obtain ⟨a, ha, r, hr, hra⟩ := h
      exact ⟨r, hr, f a, Or.inl ⟨a, ha, hra, rfl⟩⟩
    · exact ⟨p, le_rfl, s₀, Or.inr ⟨fun a ha r hr hra => h ⟨a, ha, r, hr, hra⟩, rfl⟩⟩
  · rintro q hq s (⟨a, ha, h1, rfl⟩ | ⟨h1, -⟩)
    · exact hm a (hQ ha).1 q h1 _ (hf a ha)
    · obtain ⟨r, hr, s', hs'⟩ := hd q hq
      obtain ⟨a, ha, r', hr', hra⟩ := hpre r ⟨hr.trans hq, s', hs'⟩
      exact absurd hra (h1 a ha r' (hr'.trans hr))

end
end Erdos1167.FO
