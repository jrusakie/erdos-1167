import FirstOrder.Sentence
import ForcingToolkit.Reading
import Erdos1167.Partition

/-!
# The sentence `Q` says what `erdos_1167` says

`Erdos1167.Statement` is the statement of `google-deepmind/formal-conjectures`, copied in `Erdos1167/Partition.lean`.

* `realize_Q`: in the structure `(ZFSet, ∈)` the sentence `Q` is a statement about sets, and the bijections and injections in it are functions between the types of members.
* `arrowZ_iff`: if the types `A`, `G` are copies of the sets `X`, `Γ`, then the partition relation for the sets is `Arrow` for the types.
* `realize_Q_iff_statement`: the theorem.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula ZFUniverse Cardinal
open Erdos1176.Sent

namespace Erdos1167.FO

universe u

/-! ## Reading the formulas in `ZFSet` -/

section formulas
variable {n : ℕ} (v : Fin n → ZFSet.{u})

@[simp] theorem realize_two (a : Fin n) : Realize E.{u} v (two a) ↔ ∃ x ∈ v a, ∃ y ∈ v a, x ≠ y := by
  simp [two, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

@[simp] theorem realize_isPow (a L : Fin n) : Realize E.{u} v (isPow a L) ↔ v a = (v L).powerset := by
  rw [ZFSet.ext_iff]
  simp [isPow, Realize, Fin.snoc, Fin.castPred, Fin.castLT, E, ← iff_def]

theorem realize_injection (f d r : Fin n) : Realize E.{u} v (injection f d r) ↔ ZFSet.IsFunc (v d) (v r) (v f) ∧
    ∀ x ∈ v d, ∀ y ∈ v d, ∀ z, ZFSet.pair x z ∈ v f → ZFSet.pair y z ∈ v f → x = y := by
  simp only [injection, realize_rename, Realize, realize_mapsTo, realize_edge]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, E]
  exact fun _ => ⟨fun h x hx y hy z => h x y z hx hy, fun h x y z hx hy => h x hx y hy z⟩

/-- `size k s`: a bijection between the types of members. -/
@[simp] theorem realize_size (k s : Fin n) : Realize E.{u} v (size k s) ↔ Nonempty (v k ≃ v s) := by
  have h1 : Realize E.{u} v (size k s) ↔ ∃ f, ZFSet.IsFunc (v k) (v s) f ∧
      ((∀ x ∈ v k, ∀ y ∈ v k, ∀ z, ZFSet.pair x z ∈ f → ZFSet.pair y z ∈ f → x = y) ∧ ∀ y ∈ v s, ∃ x ∈ v k, ZFSet.pair x y ∈ f) := by
    simp only [size, realize_rename, Realize, realize_injection, realize_bAll, realize_bEx, realize_edge, and_assoc]
    simp [Fin.snoc, Fin.castPred, Fin.castLT]
  rw [h1, ex_isFunc (fun r => (∀ x ∈ v k, ∀ y ∈ v k, ∀ z, r x z → r y z → x = y) ∧ ∀ y ∈ v s, ∃ x ∈ v k, r x y)]
  constructor
  · rintro ⟨g, hg, hs⟩
    refine ⟨Equiv.ofBijective g ⟨fun x y h => Subtype.ext (hg x.1 x.2 y.1 y.2 (g x).1 ⟨x.2, rfl⟩ ⟨y.2, by rw [h]⟩), fun y => ?_⟩⟩
    obtain ⟨x, hx, _, h⟩ := hs y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  · rintro ⟨g⟩
    refine ⟨g, fun x hx y hy z => ?_, fun y hy => ⟨(g.symm ⟨y, hy⟩).1, (g.symm ⟨y, hy⟩).2, (g.symm ⟨y, hy⟩).2, by simp⟩⟩
    rintro ⟨_, h1⟩ ⟨_, h2⟩
    exact congrArg Subtype.val (g.injective (Subtype.ext (h1.trans h2.symm)))

/-- `|T| ≤ |Y|`. -/
def R0 (T Y : ZFSet.{u}) : Prop := Nonempty (T ↪ Y)

/-- `|T| + 1 ≤ |Y|`: there is an injection that is not onto. -/
def R1 (T Y : ZFSet.{u}) : Prop := ∃ g : T ↪ Y, ∃ y, ∀ x, g x ≠ y

@[simp] theorem realize_injects1 (T Y : Fin n) : Realize E.{u} v (injects1 T Y) ↔ R1 (v T) (v Y) := by
  have h1 : Realize E.{u} v (injects1 T Y) ↔ ∃ f, ZFSet.IsFunc (v T) (v Y) f ∧
      ((∀ x ∈ v T, ∀ y ∈ v T, ∀ z, ZFSet.pair x z ∈ f → ZFSet.pair y z ∈ f → x = y) ∧ ∃ y ∈ v Y, ∀ x ∈ v T, ¬ ZFSet.pair x y ∈ f) := by
    simp only [injects1, realize_rename, Realize, realize_injection, realize_bAll, realize_bEx, Formula.neg, realize_edge, and_assoc]
    simp [Fin.snoc, Fin.castPred, Fin.castLT]
  rw [h1, ex_isFunc (fun r => (∀ x ∈ v T, ∀ y ∈ v T, ∀ z, r x z → r y z → x = y) ∧ ∃ y ∈ v Y, ∀ x ∈ v T, ¬ r x y)]
  constructor
  · rintro ⟨g, hg, y, hy, hs⟩
    exact ⟨⟨g, fun x y h => Subtype.ext (hg x.1 x.2 y.1 y.2 (g x).1 ⟨x.2, rfl⟩ ⟨y.2, by rw [h]⟩)⟩, ⟨y, hy⟩,
      fun x h => hs x.1 x.2 ⟨x.2, congrArg Subtype.val h⟩⟩
  · rintro ⟨g, y, hy⟩
    refine ⟨g, fun x hx y hy z => ?_, y.1, y.2, fun x hx => ?_⟩
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      exact congrArg Subtype.val (g.injective (Subtype.ext (h1.trans h2.symm)))
    · rintro ⟨_, h⟩
      exact hy _ (Subtype.ext h)

/-- `F` assigns to every subset of `X` with `|k|` elements exactly one `i`, and `i ∈ Γ`. -/
def ColZ (F X k Γ : ZFSet.{u}) : Prop := ∀ s ⊆ X, Nonempty (k ≃ s) → ∃ i ∈ Γ, ∀ j, ZFSet.pair s j ∈ F ↔ j = i

@[simp] theorem realize_colouring (F X k Γ : Fin n) : Realize E.{u} v (colouring F X k Γ) ↔ ColZ (v F) (v X) (v k) (v Γ) := by
  simp only [colouring, realize_rename, Realize, realize_subset, realize_size, realize_bEx, Formula.iff, realize_edge, ColZ]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, ← iff_def]

@[simp] theorem realize_homog (F Y k i : Fin n) : Realize E.{u} v (homog F Y k i) ↔ ∀ s ⊆ v Y, Nonempty (v k ≃ s) → ZFSet.pair s (v i) ∈ v F := by
  simp only [homog, realize_rename, Realize, realize_subset, realize_size, realize_edge]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

/-- The partition relation for sets; `R T_i Y` says that `Y` is large enough. -/
def ArrowZ (R : ZFSet.{u} → ZFSet.{u} → Prop) (X k Γ T : ZFSet.{u}) : Prop :=
  ∀ F, ColZ F X k Γ → ∃ i ∈ Γ, ∃ t, ZFSet.pair i t ∈ T ∧ ∃ Y ⊆ X, R t Y ∧ ∀ s ⊆ Y, Nonempty (k ≃ s) → ZFSet.pair s i ∈ F

@[simp] theorem realize_arrow (X k Γ T : Fin n) : Realize E.{u} v (arrow X k Γ T) ↔ ArrowZ R0 (v X) (v k) (v Γ) (v T) := by
  simp only [arrow, realize_rename, Realize, realize_subset, realize_colouring, realize_homog, realize_injects, realize_bEx, realize_edge, ArrowZ, R0]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

@[simp] theorem realize_arrow1 (X k Γ T : Fin n) : Realize E.{u} v (arrow1 X k Γ T) ↔ ArrowZ R1 (v X) (v k) (v Γ) (v T) := by
  simp only [arrow1, realize_rename, Realize, realize_subset, realize_colouring, realize_homog, realize_injects1, realize_bEx, realize_edge, ArrowZ]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

end formulas

/-- `T` is a function with domain `Γ`. -/
def FunOn (T Γ : ZFSet.{u}) : Prop := (∀ p ∈ T, ∃ x ∈ Γ, ∃ y, p = ZFSet.pair x y) ∧ ∀ x ∈ Γ, ∃! y, ZFSet.pair x y ∈ T

/-- **The meaning of `Q` in the universe of sets.** -/
theorem realize_Q : Realize E.{u} Fin.elim0 Q ↔ ∀ r ∈ om.{u}, (∃ x ∈ r, ∃ y ∈ r, x ≠ y) → ∀ L : ZFSet.{u}, Nonempty (om.{u} ↪ L) →
    ∀ Γ : ZFSet.{u}, (∃ x ∈ Γ, ∃ y ∈ Γ, x ≠ y) → ∀ T, FunOn T Γ → (∀ i t, ZFSet.pair i t ∈ T → Nonempty ((insert r r : ZFSet) ↪ t)) →
      ArrowZ R1 L.powerset (insert r r) Γ T → ArrowZ R0 L r Γ T := by
  simp only [Q, Realize, realize_isOmega, realize_bAll, realize_two, realize_successor, realize_injects, realize_functionOn, realize_edge,
    realize_isPow, realize_arrow, realize_arrow1]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, FunOn]

/-! ## From sets to types and back -/

noncomputable section

theorem R0_iff {T Y : ZFSet.{u}} {B C : Type u} (b : B ≃ T) (c : C ≃ Y) : R0 T Y ↔ #B ≤ #C := by
  rw [R0, Cardinal.le_def]
  exact ⟨fun ⟨g⟩ => ⟨(b.toEmbedding.trans g).trans c.symm.toEmbedding⟩, fun ⟨g⟩ => ⟨(b.symm.toEmbedding.trans g).trans c.toEmbedding⟩⟩

theorem R1_iff {T Y : ZFSet.{u}} {B C : Type u} (b : B ≃ T) (c : C ≃ Y) : R1 T Y ↔ #B + 1 ≤ #C := by
  rw [← mk_option, Cardinal.le_def]
  constructor
  · rintro ⟨g, y, hy⟩
    exact ⟨((b.toEmbedding.trans g).trans c.symm.toEmbedding).optionElim (c.symm y) fun ⟨x, hx⟩ => hy (b x) (c.symm.injective hx)⟩
  · rintro ⟨g⟩
    refine ⟨((b.symm.toEmbedding.trans Function.Embedding.some).trans g).trans c.toEmbedding, c (g none), fun x h => ?_⟩
    have := g.injective (c.injective h)
    simp at this

/-- Every type is a copy of a set. -/
theorem exists_set (A : Type u) : ∃ X : ZFSet.{u}, Nonempty (A ≃ X) := by
  refine ⟨(#A).ord.toZFSet, lift_mk_eq'.1 ?_⟩
  rw [mk_toZFSet, card_ord]
  simp

/-- Every set is a copy of a type. -/
theorem exists_type (X : ZFSet.{u}) : ∃ A : Type u, Nonempty (A ≃ X) := ⟨Shrink.{u} X, ⟨(equivShrink X).symm⟩⟩

section image
variable {A : Type u} {X : ZFSet.{u}} (a : A ≃ X)

/-- The subset of `X` that corresponds to a subset of `A`. -/
def im (S : Set A) : ZFSet.{u} := ZFSet.range fun x : S => (a x.1).1

theorem mem_im {S : Set A} {y : ZFSet.{u}} : y ∈ im a S ↔ ∃ x ∈ S, (a x).1 = y := by
  rw [im, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem apply_mem_im {S : Set A} {x : A} : (a x).1 ∈ im a S ↔ x ∈ S := by
  rw [mem_im]
  exact ⟨fun ⟨y, hy, h⟩ => a.injective (Subtype.ext h) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem im_subset (S : Set A) : im a S ⊆ X := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := (mem_im a).1 hy
  exact (a x).2

theorem im_subset_im {S S' : Set A} : im a S ⊆ im a S' ↔ S ⊆ S' := by
  constructor
  · exact fun h x hx => (apply_mem_im a).1 (h ((apply_mem_im a).2 hx))
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := (mem_im a).1 hy
    exact (apply_mem_im a).2 (h hx)

theorem im_injective : Function.Injective (im a) := fun _ _ h =>
  Set.Subset.antisymm ((im_subset_im a).1 h.le) ((im_subset_im a).1 h.ge)

theorem exists_im {s : ZFSet.{u}} (hs : s ⊆ X) : ∃ S : Set A, im a S = s := by
  refine ⟨{x | (a x).1 ∈ s}, ZFSet.ext fun y => ?_⟩
  rw [mem_im]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨a.symm ⟨y, hs hy⟩, by simpa using hy, by simp⟩⟩

/-- A subset of `A` and its image have the same number of elements. -/
def imEquiv (S : Set A) : S ≃ im a S :=
  Equiv.ofBijective (fun x => ⟨(a x.1).1, (apply_mem_im a).2 x.2⟩) ⟨fun x y h => by
    have h := congrArg Subtype.val h
    exact Subtype.ext (a.injective (Subtype.ext h)), fun ⟨y, hy⟩ => by
    obtain ⟨x, hx, rfl⟩ := (mem_im a).1 hy
    exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- The subsets of `X` are a copy of the subsets of `A`. -/
def powEquiv : Set A ≃ X.powerset :=
  Equiv.ofBijective (fun S => ⟨im a S, ZFSet.mem_powerset.2 (im_subset a S)⟩) ⟨fun _ _ h => im_injective a (congrArg Subtype.val h), fun ⟨s, hs⟩ => by
    obtain ⟨S, rfl⟩ := exists_im a (ZFSet.mem_powerset.1 hs)
    exact ⟨S, rfl⟩⟩

/-- The subsets of `X` with `n` elements are the images of the finite subsets of `A` with `n` elements. -/
theorem equiv_im_iff {k : ZFSet.{u}} {n : ℕ} (k0 : Fin n ≃ k) (s : Finset A) : Nonempty (k ≃ im a (s : Set A)) ↔ s.card = n := by
  have h1 : Nonempty (k ≃ im a (s : Set A)) ↔ Nonempty (s ≃ Fin n) :=
    ⟨fun ⟨e⟩ => ⟨((imEquiv a (s : Set A)).trans e.symm).trans k0.symm⟩, fun ⟨e⟩ => ⟨(k0.symm.trans e.symm).trans (imEquiv a (s : Set A))⟩⟩
  rw [h1, ← Fintype.card_eq]
  simp

theorem exists_finset {k : ZFSet.{u}} {n : ℕ} (k0 : Fin n ≃ k) {s : ZFSet.{u}} (hs : s ⊆ X) (hk : Nonempty (k ≃ s)) :
    ∃ S : Finset A, S.card = n ∧ im a (S : Set A) = s := by
  obtain ⟨S, rfl⟩ := exists_im a hs
  obtain ⟨e⟩ := hk
  have : Finite S := Finite.of_equiv _ ((k0.trans e).trans (imEquiv a S).symm)
  have hS : ((Set.toFinite S).toFinset : Set A) = S := Set.Finite.coe_toFinset _
  exact ⟨(Set.toFinite S).toFinset, (equiv_im_iff a k0 _).1 (by rw [hS]; exact ⟨e⟩), by rw [hS]⟩

end image

/-- **The partition relation for sets is the partition relation for types.** Here `A`, `G` are copies of `X`, `Γ`; `k` has `n` members; `T` is the function `g i ↦ t i`; and
`R (t i) Y` says that `Y` has at least `ν i` members. -/
theorem arrowZ_iff {R : ZFSet.{u} → ZFSet.{u} → Prop} {X k Γ T : ZFSet.{u}} {n : ℕ} (k0 : Fin n ≃ k) {A G : Type u} [Nonempty G] (a : A ≃ X) (g : G ≃ Γ)
    {t : G → ZFSet.{u}} (ht : ∀ i y, ZFSet.pair (g i).1 y ∈ T ↔ y = t i) {ν : G → Cardinal.{u}} (hR : ∀ i (H : Set A), R (t i) (im a H) ↔ ν i ≤ #H) :
    ArrowZ R X k Γ T ↔ Arrow #A n ν := by
  classical
  constructor
  · intro h
    refine arrow_of_le rfl fun f => ?_
    let F : ZFSet.{u} := ZFSet.range fun s : Finset A => ZFSet.pair (im a (s : Set A)) (g (f s)).1
    have hF : ∀ (s : Finset A) (j : ZFSet.{u}), ZFSet.pair (im a (s : Set A)) j ∈ F ↔ j = (g (f s)).1 := by
      intro s j
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨s', h⟩
        obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 h
        rw [← Finset.coe_injective (im_injective a h1), h2]
      · rintro rfl
        exact ⟨s, rfl⟩
    obtain ⟨i, hi, t', ht', Y, hY, hYR, hH⟩ := h F fun s hs hk => by
      obtain ⟨S, -, rfl⟩ := exists_finset a k0 hs hk
      exact ⟨_, (g (f S)).2, hF S⟩
    obtain ⟨i, rfl⟩ : ∃ i0, (g i0).1 = i := ⟨g.symm ⟨i, hi⟩, by simp⟩
    obtain ⟨H, rfl⟩ := exists_im a hY
    obtain rfl := (ht i t').1 ht'
    refine ⟨i, H, (hR i H).1 hYR, fun s hs hsH => ?_⟩
    exact (g.injective (Subtype.ext ((hF s _).1 (hH _ ((im_subset_im a).2 hsH) ((equiv_im_iff a k0 s).2 hs))))).symm
  · intro h F hF
    have hf : ∀ s : Finset A, ∃ i : G, s.card = n → ∀ j, ZFSet.pair (im a (s : Set A)) j ∈ F ↔ j = (g i).1 := by
      intro s
      by_cases hs : s.card = n
      · obtain ⟨i, hi, h⟩ := hF _ (im_subset a _) ((equiv_im_iff a k0 s).2 hs)
        exact ⟨g.symm ⟨i, hi⟩, fun _ => by simpa using h⟩
      · exact ⟨Classical.arbitrary G, fun h => absurd h hs⟩
    choose f hf using hf
    obtain ⟨i, H, hH, h1⟩ := h A rfl f
    refine ⟨(g i).1, (g i).2, t i, (ht i _).2 rfl, im a H, im_subset a H, (hR i H).2 hH.ge, fun s hs hk => ?_⟩
    obtain ⟨S, hS, rfl⟩ := exists_finset a k0 (hs.trans (im_subset a H)) hk
    rw [hf S hS, h1 S hS ((im_subset_im a).1 hs)]

/-! ## The theorem -/

/-- The members of `ω` are the finite von Neumann ordinals. -/
theorem mem_om {r : ZFSet.{u}} : r ∈ om.{u} ↔ ∃ n : ℕ, r = (n : Ordinal.{u}).toZFSet := by
  rw [om, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

theorem fin_equiv (n : ℕ) : Nonempty (Fin n ≃ (n : Ordinal.{u}).toZFSet) := lift_mk_eq'.1 (by rw [mk_toZFSet]; simp)

theorem fin_equiv_succ (n : ℕ) : Nonempty (Fin (n + 1) ≃ (insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet : ZFSet)) := by
  rw [← Ordinal.toZFSet_add_one, ← Nat.cast_add_one]
  exact fin_equiv (n + 1)

theorem two_iff {X : ZFSet.{u}} {A : Type*} (a : A ≃ X) : (∃ x ∈ X, ∃ y ∈ X, x ≠ y) ↔ Nontrivial A := by
  rw [nontrivial_iff]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨a.symm ⟨x, hx⟩, a.symm ⟨y, hy⟩, fun he => h (congrArg Subtype.val (a.symm.injective he))⟩
  · rintro ⟨x, y, h⟩
    exact ⟨a x, (a x).2, a y, (a y).2, fun he => h (a.injective (Subtype.ext he))⟩

theorem om_embeds_iff {X : ZFSet.{u}} {A : Type u} (a : A ≃ X) : Nonempty (om.{u} ↪ X) ↔ ℵ₀ ≤ #A := by
  obtain ⟨e⟩ : Nonempty (ULift.{u} ℕ ≃ om.{u}) := lift_mk_eq'.1 (by rw [om, mk_toZFSet, Ordinal.card_omega0]; simp)
  rw [← R0, R0_iff e a]
  simp

theorem fin_embeds_iff {k X : ZFSet.{u}} {n : ℕ} (k0 : Fin n ≃ k) {A : Type u} (a : A ≃ X) : Nonempty (k ↪ X) ↔ (n : Cardinal.{u}) ≤ #A := by
  rw [← R0, R0_iff (Equiv.ulift.{u}.trans k0) a]
  simp

/-- The two partition relations of the problem, when the sets `L`, `Γ` and `T` are copies of `A`, `G` and `ν`. -/
theorem arrowZ_iff_pair {n : ℕ} {L Γ T : ZFSet.{u}} {A G : Type u} [Nonempty G] (a : A ≃ L) (g : G ≃ Γ) {t : G → ZFSet.{u}}
    (ht : ∀ i y, ZFSet.pair (g i).1 y ∈ T ↔ y = t i) {B : G → Type u} (b : ∀ i, B i ≃ t i) :
    (ArrowZ R1 L.powerset (insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet) Γ T ↔ Arrow (2 ^ #A) (n + 1) fun i => #(B i) + 1) ∧
      (ArrowZ R0 L (n : Ordinal.{u}).toZFSet Γ T ↔ Arrow #A n fun i => #(B i)) := by
  obtain ⟨k0⟩ := fin_equiv.{u} n
  obtain ⟨k1⟩ := fin_equiv_succ.{u} n
  rw [← mk_set]
  exact ⟨arrowZ_iff k1 (powEquiv a) g ht fun i H => R1_iff (b i) (imEquiv (powEquiv a) H), arrowZ_iff k0 a g ht fun i H => R0_iff (b i) (imEquiv a H)⟩

/-- **Faithfulness.** The first-order sentence `Q`, read in the universe of sets, is the statement `erdos_1167` of
`google-deepmind/formal-conjectures`. -/
theorem realize_Q_iff_statement : Realize ZFUniverse.E.{u} Fin.elim0 Q ↔ Erdos1167.Statement.{u} := by
  rw [realize_Q]
  constructor
  · intro h r hr lam hlam γ hγ κ hκ h1
    have hnt : Nontrivial γ.ToType := by
      rw [← one_lt_iff_nontrivial, mk_toType]
      exact Cardinal.one_lt_two.trans_le (by simpa using Ordinal.card_le_card hγ)
    obtain ⟨L, ⟨a⟩⟩ := exists_set lam.out
    obtain ⟨Γ, ⟨g⟩⟩ := exists_set γ.ToType
    choose t ht using fun i => exists_set (κ i).out
    have b := fun i => (ht i).some
    let T : ZFSet.{u} := ZFSet.range fun i => ZFSet.pair (g i).1 (t i)
    have hT : ∀ i y, ZFSet.pair (g i).1 y ∈ T ↔ y = t i := by
      intro i y
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨i', h⟩
        obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 h
        rw [← g.injective (Subtype.ext h1), h2]
      · rintro rfl
        exact ⟨i, rfl⟩
    have hT' : ∀ p ∈ T, ∃ i, ZFSet.pair (g i).1 (t i) = p := fun p hp => ZFSet.mem_range.1 hp
    obtain ⟨c1, c2⟩ := arrowZ_iff_pair (n := r) a g hT b
    simp only [mk_out] at c1 c2
    rw [cardinalPartitionRel_iff] at h1 ⊢
    obtain ⟨k0⟩ := fin_equiv.{u} r
    obtain ⟨k1⟩ := fin_equiv_succ.{u} r
    refine c2.1 (h _ (mem_om.2 ⟨r, rfl⟩) ((two_iff k0).2 (Fin.nontrivial_iff_two_le.2 hr)) L ((om_embeds_iff a).2 (by rwa [mk_out])) Γ ((two_iff g).2 hnt) T
      ⟨fun p hp => ?_, fun x hx => ?_⟩ (fun x y hxy => ?_) (c1.2 h1))
    · obtain ⟨i, rfl⟩ := hT' p hp
      exact ⟨_, (g i).2, _, rfl⟩
    · obtain ⟨i, hi⟩ := g.surjective ⟨x, hx⟩
      obtain rfl : (g i).1 = x := congrArg Subtype.val hi
      exact ⟨t i, (hT i _).2 rfl, fun y hy => (hT i y).1 hy⟩
    · obtain ⟨i, hi⟩ := hT' _ hxy
      obtain ⟨-, rfl⟩ := ZFSet.pair_inj.1 hi
      rw [fin_embeds_iff k1 (b i), mk_out, Nat.cast_add_one]
      exact add_one_le_of_lt (hκ i)
  · intro h r hr h2 L hL Γ hΓ T hT hin hA
    obtain ⟨n, rfl⟩ := mem_om.1 hr
    obtain ⟨k0⟩ := fin_equiv.{u} n
    obtain ⟨k1⟩ := fin_equiv_succ.{u} n
    obtain ⟨A, ⟨a⟩⟩ := exists_type L
    obtain ⟨G, ⟨g⟩⟩ := exists_type Γ
    have hnt : Nontrivial G := (two_iff g).1 hΓ
    choose t ht ht' using fun i => hT.2 (g i).1 (g i).2
    choose B hB using fun i => exists_type (t i)
    have b := fun i => (hB i).some
    obtain ⟨c1, c2⟩ := arrowZ_iff_pair (n := n) a g (T := T) (t := t) (fun i y => ⟨ht' i y, fun h => h ▸ ht i⟩) b
    obtain ⟨e⟩ : Nonempty ((#G).ord.ToType ≃ G) := Cardinal.eq.1 (mk_ord_toType _)
    have hne : Nonempty (#G).ord.ToType := ⟨e.symm (Classical.arbitrary G)⟩
    have h3 := h n (Fin.nontrivial_iff_two_le.1 ((two_iff k0).1 h2)) #A ((om_embeds_iff a).1 hL) (#G).ord
      (by rw [← ord_ofNat, ord_le_ord]; exact two_le_iff.2 (exists_pair_ne G)) (fun i => #(B (e i)))
      (fun i => by
        have h4 := (fin_embeds_iff k1 (b (e i))).1 (hin _ _ (ht (e i)))
        rw [Nat.cast_add_one] at h4
        exact natCast_add_one_le_iff.1 h4)
      (cardinalPartitionRel_iff.2 (Arrow.congr e.symm (fun i => by simp) (c1.1 hA)))
    exact c2.2 (Arrow.congr e (fun _ => rfl) (cardinalPartitionRel_iff.1 h3))

end

end Erdos1167.FO
