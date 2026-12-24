import Erdos1167.Basic
import Erdos1167.ErdosRado

/-!
# The Cohen part (compare section 3 of Part I of the supplement)

"Small" means "of size `< #L`". The two results are

* `forces_isGen`: a frame gives a generic system;
* `forces_captures`: after shrinking, a given function of the Cohen extension is captured.

The first one is a counting argument. The second one is proved as follows.

* B1, `exists_closed`: every set of at most `#L` bits lies in a set `D` of at most `#L` bits such that
  the conditions with domain in `D` decide the given names by conditions with domain in `D`.
* B2, `exists_param`, `exists_condOf`: for a finite set `t` we list such a set `D` as `x t : L ⊕ L → B`.
  An index `j : L ⊕ L` is a *term*, and `x t j` is its bit at `t`.
* B3, `exists_homog`: by the Erdős–Rado theorem for six-element sets we may assume, after thinning out
  to a copy of `W' ×ₗ Fin 4`, that all the relevant data depend only on order patterns.
* B4, `pattern`: the equality of `x t j` and `x r j'` depends only on the order pattern of `(t, r)`.
* B5, `ess`, `eq_of_agree_ess`, `image_ess_eq`: a bit `x t j` determines, and is determined by, the values
  of `t` at the essential coordinates of the term `j`.
* B6, `exists_newFrame`: hence the terms, indexed by their essential coordinates, form a new frame.
* B7, `forces_captures`: a condition that decides `F t` uses a small set of terms; if `w` is in the same
  position as `y` and the same bits are decided for `w` as for `y`, then the copy of this condition decides
  the same value for the copy of `t`.
-/

open Cardinal Set

universe u

namespace Erdos1167

namespace Frames

/-! ### Small sets -/

/-- A small set has few finite subsets. -/
theorem mk_finsets_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {K : Type u} {Z : Set K} (hZ : #Z < κ) :
    #{t : Finset K // (t : Set K) ⊆ Z} < κ := by
  classical
  have h1 : #{t : Finset K // (t : Set K) ⊆ Z} ≤ #(Finset Z) := by
    refine mk_le_of_injective (f := fun t => t.1.subtype (· ∈ Z)) ?_
    rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    ext x
    have := Finset.ext_iff.1 hst
    simp only [Finset.mem_subtype, Subtype.forall] at this
    exact ⟨fun hx => (this x (hs hx)).1 hx, fun hx => (this x (ht hx)).2 hx⟩
  refine h1.trans_lt ?_
  rcases finite_or_infinite Z with h | h
  · exact (lt_aleph0_of_finite _).trans_le hκ
  · rwa [mk_finset_of_infinite]

end Frames

open Frames

/-! ### Part A: genericity -/

set_option linter.unusedVariables false in
/-- In `V₀`: genericity of the system given by a frame. -/
theorem forces_isGen {W L B : Type u} [LinearOrder W] [LinearOrder L]
    (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    (pt : Finset W → L → B) (hpt : IsFrame pt) (y : W)
    (hy : ∀ Z ⊆ Iio y, #Z < #L → ∃ w < y, ∀ z ∈ Z, z < w)
    (Z : Set W) (hyZ : y ∉ Z) (hZ : #Z < #L) (d : L) (r : Finset W → L → Prop)
    (p : Cond B #L) :
    ∃ q ≤ p, ∃ w < y, SamePos Z w y ∧
      ∀ v : Finset W, ↑v ⊆ insert y Z → v.card ≤ 2 → ∀ x < d, q.Dec (pt (insert w v) x) (r v x) := by
  have hω : ℵ₀ ≤ #L := hL.aleph0_le
  -- the set of candidates for `w` is not small
  let Y : Set W := {w | w < y ∧ SamePos Z w y}
  have hYbig : ¬ #Y < #L := by
    intro hlt
    have hsub : Y ∪ (Z ∩ Iio y) ⊆ Iio y := by
      rintro w (hw | hw)
      · exact hw.1
      · exact hw.2
    have hsm : #(Y ∪ (Z ∩ Iio y) : Set W) < #L :=
      (mk_union_le _ _).trans_lt
        (add_lt_of_lt hω hlt ((mk_le_mk_of_subset inter_subset_left).trans_lt hZ))
    obtain ⟨w, hwy, hw⟩ := hy _ hsub hsm
    have : w ∈ Y :=
      ⟨hwy, fun hwZ => lt_irrefl _ (hw w (Or.inr ⟨hwZ, hwy⟩)),
        fun z hz => ⟨fun h => h.trans hwy, fun h => hw z (Or.inr ⟨hz, h⟩)⟩⟩
    exact lt_irrefl _ (hw w (Or.inl this))
  have hnot : ∀ w ∈ Y, w ∉ insert y Z := by
    rintro w ⟨hwy, hwZ, _⟩ (h | h)
    · exact hwy.ne h
    · exact hwZ h
  -- the bits that belong to `w` determine `w`
  have key : ∀ w ∈ Y, ∀ w' ∈ Y, ∀ v v' : Finset W, (↑v : Set W) ⊆ insert y Z →
      (↑v' : Set W) ⊆ insert y Z → v.card ≤ 2 → v'.card ≤ 2 →
      ∀ x x', pt (insert w v) x = pt (insert w' v') x' → w = w' ∧ v = v' ∧ x = x' := by
    intro w hw w' hw' v v' hv hv' hc hc' x x' h
    obtain ⟨h1, h2⟩ := hpt _ _ _ _ ((Finset.card_insert_le _ _).trans (by omega))
      ((Finset.card_insert_le _ _).trans (by omega)) h
    have hwv : w ∉ v := fun h => hnot w hw (hv h)
    have hwv' : w' ∉ v' := fun h => hnot w' hw' (hv' h)
    have hww : w = w' := by
      have : w ∈ insert w' v' := h1 ▸ Finset.mem_insert_self w v
      rcases Finset.mem_insert.1 this with h | h
      · exact h
      · exact absurd (hv' h) (hnot w hw)
    subst hww
    refine ⟨rfl, ?_, h2⟩
    rw [← Finset.erase_insert hwv, h1, Finset.erase_insert hwv']
  let R : W → Set B := fun w =>
    {b | ∃ v : Finset W, ↑v ⊆ insert y Z ∧ v.card ≤ 2 ∧ ∃ x < d, pt (insert w v) x = b}
  -- some candidate has no bit in the domain of `p`
  obtain ⟨w, hwY, hwR⟩ : ∃ w ∈ Y, Disjoint (R w) p.dom := by
    by_contra hcon
    push Not at hcon
    apply hYbig
    have : ∀ w : Y, ∃ b, b ∈ R w ∧ b ∈ p.dom := fun w => Set.not_disjoint_iff.1 (hcon w w.2)
    choose f hf1 hf2 using this
    have hinj : Function.Injective (fun w : Y => (⟨f w, hf2 w⟩ : p.dom)) := by
      intro w w' h
      have h' : f w = f w' := congrArg Subtype.val h
      obtain ⟨v, hv, hc, x, -, hb⟩ := hf1 w
      obtain ⟨v', hv', hc', x', -, hb'⟩ := hf1 w'
      exact Subtype.ext
        (key _ w.2 _ w'.2 v v' hv hv' hc hc' x x' (hb.trans (h'.trans hb'.symm))).1
    exact (mk_le_of_injective hinj).trans_lt p.small
  have hRsmall : #(R w) < #L := by
    have : R w ⊆ range (fun q : {t : Finset W // (t : Set W) ⊆ insert y Z} × Iio d =>
        pt (insert w q.1.1) q.2.1) := by
      rintro b ⟨v, hv, -, x, hx, rfl⟩
      exact ⟨(⟨v, hv⟩, ⟨x, hx⟩), rfl⟩
    refine (mk_le_mk_of_subset this).trans_lt (mk_range_le.trans_lt ?_)
    rw [mk_prod, lift_id, lift_id]
    refine mul_lt_of_lt hω (mk_finsets_lt hω ?_) (hLi d)
    exact mk_insert_le.trans_lt (add_lt_of_lt hω hZ (one_lt_aleph0.trans_le hω))
  refine ⟨⟨p.dom ∪ R w, (mk_union_le _ _).trans_lt (add_lt_of_lt hω p.small hRsmall),
    fun b => (b ∈ p.dom ∧ p.val b) ∨
      ∃ v : Finset W, ↑v ⊆ insert y Z ∧ v.card ≤ 2 ∧ ∃ x < d, pt (insert w v) x = b ∧ r v x⟩,
    ⟨subset_union_left, ?_⟩, w, hwY.1, hwY.2, ?_⟩
  · intro b hb
    constructor
    · rintro (⟨-, h⟩ | ⟨v, hv, hc, x, hx, hb', -⟩)
      · exact h
      · exact absurd hb (Set.disjoint_left.1 hwR ⟨v, hv, hc, x, hx, hb'⟩)
    · exact fun h => Or.inl ⟨hb, h⟩
  · intro v hv hc x hx
    refine ⟨Or.inr ⟨v, hv, hc, x, hx, rfl⟩, ?_⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨v', hv', hc', x', hx', hb', hr⟩)
      · exact absurd h (Set.disjoint_left.1 hwR ⟨v, hv, hc, x, hx, rfl⟩)
      · obtain ⟨-, rfl, rfl⟩ := key w hwY w hwY v' v hv' hv hc' hc x' x hb'
        exact hr
    · exact fun h => Or.inr ⟨v, hv, hc, x, hx, rfl, h⟩

namespace Frames

/-- A function from a small type to `L` is strictly bounded. -/
theorem exists_bound {L : Type u} [LinearOrder L] (hL : (#L).IsRegular)
    (hLi : ∀ a : L, #(Iio a) < #L) {ι : Type u} (hι : #ι < #L) (S : ι → L) :
    ∃ d, ∀ i, S i < d := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, #(Iic (S i)) < #L := fun i => by
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt
      (add_lt_of_lt hL.aleph0_le (hLi _) (one_lt_aleph0.trans_le hL.aleph0_le))
  have h2 : #(⋃ i, Iic (S i) : Set L) < #L :=
    (card_iUnion_lt_iff_forall_of_isRegular hL hι).2 h1
  have h3 : (⋃ i, Iic (S i)) = Set.univ := eq_univ_of_forall fun d => mem_iUnion.2 (hcon d)
  rw [h3, mk_univ] at h2
  exact lt_irrefl _ h2

/-- A union of at most `κ` sets of size at most `κ` has size at most `κ`. -/
theorem mk_iUnion_le_of_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {ι α : Type u} (hι : #ι ≤ κ)
    {A : ι → Set α} (hA : ∀ i, #(A i) ≤ κ) : #(⋃ i, A i) ≤ κ :=
  (mk_iUnion_le A).trans (mul_le_of_le hκ hι (ciSup_le' hA))

/-- A set of size at most `lam` has at most `lam` small subsets. -/
theorem mk_small_subsets_le {L B : Type u} (hL : (#L).IsRegular) (hLs : ∀ c < #L, 2 ^ c < #L)
    {D : Set B} (hD : #D ≤ #L) : #{S : Set B // S ⊆ D ∧ #S < #L} ≤ #L := by
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hD
  have hcof := mk_subset_mk_lt_cof (α := L) (fun c hc => hLs c hc)
  rw [hL.cof_ord] at hcof
  have hsmall : ∀ S : {S : Set B // S ⊆ D ∧ #S < #L}, #(f '' (Subtype.val ⁻¹' S.1)) < #L :=
    fun S => mk_image_le.trans_lt
      ((mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt S.2.2)
  refine le_of_le_of_eq (mk_le_of_injective
    (f := fun S => ⟨f '' (Subtype.val ⁻¹' S.1), hsmall S⟩) ?_) hcof
  rintro ⟨S, hS, _⟩ ⟨S', hS', _⟩ h
  have h' : f '' (Subtype.val ⁻¹' S) = f '' (Subtype.val ⁻¹' S') := congrArg Subtype.val h
  have h'' := f.injective.image_injective h'
  ext b
  constructor
  · intro hb
    have : (⟨b, hS hb⟩ : D) ∈ Subtype.val ⁻¹' S' := h'' ▸ hb
    exact this
  · intro hb
    have : (⟨b, hS' hb⟩ : D) ∈ Subtype.val ⁻¹' S := h''.symm ▸ hb
    exact this

/-! ### B1. Closed supports -/

/-- **Closed supports.** Every set of size at most `lam` lies in a set `D` of size at most `lam` such
that a condition with domain contained in `D` has deciding extensions with domain contained in `D`. -/
theorem exists_closed {B L : Type u} [LinearOrder L] [WellFoundedLT L]
    (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (τ : L → PName (Cond B #L) L) (D₀ : Set B) (hD₀ : #D₀ ≤ #L) :
    ∃ D : Set B, D₀ ⊆ D ∧ #D ≤ #L ∧ ∀ p : Cond B #L, p.dom ⊆ D → ∀ a,
      ∃ r ≤ p, r.dom ⊆ D ∧ ∃ b, (τ a).forces r b := by
  have hω : ℵ₀ ≤ #L := hL.aleph0_le
  choose ext hext val hval using fun (p : Cond B #L) (a : L) => (τ a).dense p
  -- one step of the closure
  let Φ : Set B → Set B := fun D =>
    D ∪ ⋃ S : {S : Set B // S ⊆ D ∧ #S < #L}, ⋃ S' : {S : Set B // S ⊆ D ∧ #S < #L}, ⋃ a : L,
      (ext ⟨S.1, S.2.2, (· ∈ S'.1)⟩ a).dom
  have hΦ : ∀ D : Set B, #D ≤ #L → #(Φ D) ≤ #L := by
    intro D hD
    refine (mk_union_le _ _).trans (add_le_of_le hω hD ?_)
    refine mk_iUnion_le_of_le hω (mk_small_subsets_le hL hLs hD) fun S => ?_
    refine mk_iUnion_le_of_le hω (mk_small_subsets_le hL hLs hD) fun S' => ?_
    exact mk_iUnion_le_of_le hω le_rfl fun a => (ext _ a).small.le
  -- iterate it `lam` times
  obtain ⟨E, hE⟩ : ∃ E : L → Set B, ∀ a, E a = D₀ ∪ ⋃ b : Iio a, Φ (E b) :=
    ⟨WellFoundedLT.fix (fun a ih => D₀ ∪ ⋃ b : Iio a, Φ (ih b b.2)), fun a =>
      WellFoundedLT.fix_eq _ a⟩
  have hE0 : ∀ a, D₀ ⊆ E a := fun a => by
    rw [hE a]
    exact subset_union_left
  have hEΦ : ∀ {b a}, b < a → Φ (E b) ⊆ E a := fun {b a} h => by
    rw [hE a]
    exact (subset_iUnion (fun b : Iio a => Φ (E b)) ⟨b, h⟩).trans subset_union_right
  have hEmono : ∀ {b a}, b ≤ a → E b ⊆ E a := fun {b a} h => by
    rcases h.eq_or_lt with rfl | h
    · exact Subset.rfl
    · exact subset_union_left.trans (hEΦ h)
  have hEcard : ∀ a, #(E a) ≤ #L := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rw [hE a]
      refine (mk_union_le _ _).trans (add_le_of_le hω hD₀ ?_)
      exact mk_iUnion_le_of_le hω (hLi a).le fun b => hΦ _ (ih b b.2)
  obtain ⟨a₀⟩ : Nonempty L := mk_ne_zero_iff.1 hL.ne_zero
  refine ⟨⋃ a, E a, (hE0 a₀).trans (subset_iUnion E a₀), mk_iUnion_le_of_le hω le_rfl hEcard, ?_⟩
  intro p hp a
  -- the domain of `p` is contained in one of the sets
  choose α hα using fun b : p.dom => mem_iUnion.1 (hp b.2)
  obtain ⟨c, hc⟩ := exists_bound hL hLi p.small α
  obtain ⟨c', hc'⟩ := exists_bound hL hLi (ι := PUnit.{u + 1})
    ((lt_aleph0_of_finite _).trans_le hω) (fun _ => c)
  have hpc : p.dom ⊆ E c := fun b hb => hEmono (hc ⟨b, hb⟩).le (hα ⟨b, hb⟩)
  let S' : Set B := {b | b ∈ p.dom ∧ p.val b}
  have hS' : S' ⊆ E c ∧ #S' < #L :=
    ⟨fun b hb => hpc hb.1, (mk_le_mk_of_subset fun b hb => hb.1).trans_lt p.small⟩
  let p' : Cond B #L := ⟨p.dom, p.small, (· ∈ S')⟩
  have hp' : p' ≤ p := ⟨Subset.rfl, fun b hb => ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩⟩
  refine ⟨ext p' a, (hext p' a).trans hp', ?_, val p' a, hval p' a⟩
  refine Subset.trans ?_ ((hEΦ (hc' PUnit.unit)).trans (subset_iUnion E c'))
  refine Subset.trans ?_ subset_union_right
  refine Subset.trans ?_ (subset_iUnion _ (⟨p.dom, hpc, p.small⟩ : {S : Set B // S ⊆ E c ∧ #S < #L}))
  refine Subset.trans ?_ (subset_iUnion _ (⟨S', hS'⟩ : {S : Set B // S ⊆ E c ∧ #S < #L}))
  exact subset_iUnion (fun a => (ext p' a).dom) a

/-! ### B2. Terms -/

/-- The closed supports, parametrised by `L ⊕ L`; the left half lists the given bits. -/
theorem exists_param {B L : Type u} [LinearOrder L] [WellFoundedLT L]
    (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (τ : L → PName (Cond B #L) L) (f : L → B) :
    ∃ x : L ⊕ L → B, (∀ a, x (Sum.inl a) = f a) ∧ ∀ p : Cond B #L, p.dom ⊆ range x → ∀ a,
      ∃ r ≤ p, r.dom ⊆ range x ∧ ∃ b, (τ a).forces r b := by
  obtain ⟨D, hD₀, hD, h⟩ := exists_closed hL hLi hLs τ (range f) mk_range_le
  obtain ⟨a₀⟩ : Nonempty L := mk_ne_zero_iff.1 hL.ne_zero
  have : Nonempty D := ⟨⟨f a₀, hD₀ (mem_range_self a₀)⟩⟩
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hD
  have hr : range (Sum.elim f fun a => ((Function.invFun g a : D) : B)) = D := by
    rw [Sum.elim_range]
    refine Subset.antisymm (union_subset hD₀ ?_) (Subset.trans ?_ subset_union_right)
    · rintro _ ⟨a, rfl⟩
      exact (Function.invFun g a).2
    · intro b hb
      obtain ⟨a, ha⟩ := Function.invFun_surjective g.injective ⟨b, hb⟩
      exact ⟨a, congrArg Subtype.val ha⟩
  refine ⟨Sum.elim f fun a => ((Function.invFun g a : D) : B), fun a => rfl, ?_⟩
  rw [hr]
  exact h

/-- The condition with domain `x '' s`, which is true at the bits with a name in `s'`. -/
def condOf {B I : Type u} {c : Cardinal.{u}} (x : I → B) (s : Set I) (hs : #s < c) (s' : Set I) :
    Cond B c :=
  ⟨x '' s, mk_image_le.trans_lt hs, fun b => ∃ j ∈ s, j ∈ s' ∧ x j = b⟩

/-- Every condition with domain contained in the range of `x` is equivalent to some `condOf x`. -/
theorem exists_condOf {B I : Type u} {c : Cardinal.{u}} (x : I → B) (r : Cond B c)
    (hr : r.dom ⊆ range x) :
    ∃ (s : Set I) (hs : #s < c) (s' : Set I), r ≤ condOf x s hs s' ∧ condOf x s hs s' ≤ r := by
  choose j hj using fun b : r.dom => hr b.2
  have hdom : x '' range j = r.dom := by
    ext b
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      rw [hj]
      exact b.2
    · intro hb
      exact ⟨j ⟨b, hb⟩, mem_range_self _, hj ⟨b, hb⟩⟩
  have hs : #(range j) < c := mk_range_le.trans_lt r.small
  have hval : ∀ b ∈ r.dom, (r.val b ↔ (condOf x (range j) hs {i | r.val (x i)}).val b) := by
    intro b hb
    constructor
    · intro h
      refine ⟨j ⟨b, hb⟩, mem_range_self _, ?_, hj ⟨b, hb⟩⟩
      change r.val (x (j ⟨b, hb⟩))
      rwa [hj]
    · rintro ⟨i, -, hi, rfl⟩
      exact hi
  refine ⟨range j, hs, {i | r.val (x i)}, ⟨hdom.le, fun b hb => hval b (hdom ▸ hb)⟩,
    ⟨hdom.ge, fun b hb => (hval b hb).symm⟩⟩

/-! ### B3. Homogeneity -/

/-- A well-order all of whose proper initial segments have size less than `#H` embeds in every
well-ordered set `H`. -/
theorem exists_emb {Ω W : Type u} [LinearOrder Ω] [WellFoundedLT Ω] [LinearOrder W]
    [WellFoundedLT W] {H : Set W} (h : ∀ a : Ω, #(Iio a) < #H) :
    ∃ φ : Ω ↪o W, ∀ a, φ a ∈ H := by
  rcases PrincipalSeg.trichotomy (α := H) (β := Ω) (· < ·) (· < ·) with f | f | f
  · -- `H` cannot be a proper initial segment
    refine absurd (h f.top) (not_lt.2 ?_)
    refine mk_le_of_injective (f := fun a : H => (⟨f a, f.lt_top a⟩ : Iio f.top)) ?_
    intro a b hab
    exact f.injective (congrArg Subtype.val hab)
  · have hf : StrictMono fun a : Ω => ((f.symm a : H) : W) := fun a b hab =>
      f.symm.map_rel_iff.2 hab
    exact ⟨OrderEmbedding.ofStrictMono _ hf, fun a => (f.symm a).2⟩
  · have hf : StrictMono fun a : Ω => ((f a : H) : W) := fun a b hab => f.map_rel_iff.2 hab
    exact ⟨OrderEmbedding.ofStrictMono _ hf, fun a => (f a).2⟩

/-- Proper initial segments of `W' ×ₗ Fin 4` are small if those of `W'` are. -/
theorem mk_Iio_lex_lt {W' : Type u} [LinearOrder W'] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h : ∀ a : W', #(Iio a) < κ) (z : W' ×ₗ Fin 4) : #(Iio z) < κ := by
  have h1 : #(Iic (ofLex z).1) < κ := by
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt (add_lt_of_lt hκ (h _) (one_lt_aleph0.trans_le hκ))
  have h2 : #(Iic (ofLex z).1 × Fin 4) < κ := by
    rw [mk_prod]
    refine mul_lt_of_lt hκ (by simpa using h1) ?_
    exact (lift_lt_aleph0.2 (lt_aleph0_of_finite _)).trans_le hκ
  refine (mk_le_of_injective (f := fun a : Iio z =>
    ((⟨(ofLex a.1).1, ?_⟩, (ofLex a.1).2) : Iic (ofLex z).1 × Fin 4)) ?_).trans_lt h2
  · exact Prod.Lex.monotone_fst_ofLex a.2.le
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Subtype.ext (ofLex.injective (Prod.ext (congrArg Subtype.val hab.1) hab.2))

/-- The Erdős–Rado theorem for six-element sets, as it is used here. -/
def ER6 (W : Type u) [LinearOrder W] (ν : Cardinal.{u}) : Prop :=
  ∀ {C : Type u}, #C ≤ ν → ∀ f : Finset W → C, ∃ H : Set W, #H = Order.succ ν ∧
    ∃ c, ∀ s : Finset W, ↑s ⊆ H → s.card = 6 → f s = c

/-- **Homogeneity.** After thinning out, the colour of a pair of finite sets depends only on the
positions of the two sets in an increasing sequence of length six. -/
theorem exists_homog {W W' : Type u} [LinearOrder W] [WellFoundedLT W] [LinearOrder W']
    [WellFoundedLT W'] {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hER : ER6 W ν)
    (hWi : ∀ a : W', #(Iio a) < Order.succ ν) {C : Type u} [Nonempty C] (hC : #C ≤ ν)
    (c : Finset W → Finset W → C) :
    ∃ φ : (W' ×ₗ Fin 4) ↪o W, ∀ (o o' : Fin 6 ↪o W' ×ₗ Fin 4) (e e' : Finset (Fin 6)),
      c ((e.map o.toEmbedding).map φ.toEmbedding) ((e'.map o.toEmbedding).map φ.toEmbedding) =
      c ((e.map o'.toEmbedding).map φ.toEmbedding) ((e'.map o'.toEmbedding).map φ.toEmbedding) := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  -- the colour of a six-element set
  let f : Finset W → (Finset (Fin 6) × Finset (Fin 6) → C) := fun s =>
    if h : s.card = 6 then fun e =>
      c (e.1.map (s.orderEmbOfFin h).toEmbedding) (e.2.map (s.orderEmbOfFin h).toEmbedding)
    else fun _ => c₀
  have hcol : #(Finset (Fin 6) × Finset (Fin 6) → C) ≤ ν := by
    rw [mk_arrow, lift_id'.{0, u}]
    refine (power_le_power_right hC).trans ?_
    rw [mk_fintype, lift_natCast]
    exact power_nat_le hν
  obtain ⟨H, hH, c₁, hc₁⟩ := hER hcol f
  obtain ⟨φ, hφ⟩ := exists_emb (Ω := W' ×ₗ Fin 4) (H := H) (by
    rw [hH]
    exact mk_Iio_lex_lt (hν.trans (Order.le_succ ν)) hWi)
  refine ⟨φ, fun o o' e e' => ?_⟩
  have key : ∀ o : Fin 6 ↪o W' ×ₗ Fin 4,
      c ((e.map o.toEmbedding).map φ.toEmbedding) ((e'.map o.toEmbedding).map φ.toEmbedding) =
        c₁ (e, e') := by
    intro o
    let s : Finset W := (Finset.univ.map o.toEmbedding).map φ.toEmbedding
    have hs : s.card = 6 := by simp [s]
    have hsH : ↑s ⊆ H := by
      intro w hw
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hw)
      exact hφ a
    have h1 : (φ ∘ o : Fin 6 → W) = s.orderEmbOfFin hs :=
      Finset.orderEmbOfFin_unique hs (fun i => by simp [s]) (φ.strictMono.comp o.strictMono)
    have h2 : ∀ e : Finset (Fin 6), (e.map o.toEmbedding).map φ.toEmbedding =
        e.map (s.orderEmbOfFin hs).toEmbedding := by
      intro e
      rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image]
      refine Finset.image_congr fun i _ => ?_
      exact congrFun h1 i
    have h3 := congrFun (hc₁ s hsH hs) (e, e')
    simp only [f, hs, dite_true] at h3
    rw [h2, h2]
    exact h3
  rw [key o, key o']

/-! ### B4. Order patterns -/

/-- Two families with at most six members and the same order pattern are cut out in the same way
of two increasing sequences of length six. -/
theorem exists_common_index {Ω A : Type*} [LinearOrder Ω] [NoMaxOrder Ω] [Nonempty Ω] [Fintype A]
    (hA : Fintype.card A ≤ 6) (T T' : A → Ω) (h : ∀ a b, T a < T b ↔ T' a < T' b) :
    ∃ (o o' : Fin 6 ↪o Ω) (e : A → Fin 6), (∀ a, o (e a) = T a) ∧ ∀ a, o' (e a) = T' a := by
  classical
  have heq : ∀ a b, T a = T b → T' a = T' b := by
    intro a b hab
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact absurd ((h b a).2 hlt) (by rw [hab]; exact lt_irrefl _)
    · exact absurd ((h a b).2 hlt) (by rw [hab]; exact lt_irrefl _)
  let u : Finset Ω := Finset.univ.image T
  have hu : u.card ≤ 6 := Finset.card_image_le.trans hA
  let o₀ := u.orderEmbOfFin rfl
  have ho₀ : ∀ k, ∃ a, T a = o₀ k := fun k => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (u.orderEmbOfFin_mem rfl k)
    exact ⟨a, ha⟩
  choose a ha using ho₀
  -- a point above everything
  obtain ⟨z, hz⟩ : ∃ z, ∀ a, T a < z ∧ T' a < z := by
    obtain ⟨z₀, hz₀⟩ := (finite_range (Sum.elim T T')).bddAbove
    obtain ⟨z, hz⟩ := exists_gt z₀
    exact ⟨z, fun a => ⟨(hz₀ ⟨Sum.inl a, rfl⟩).trans_lt hz, (hz₀ ⟨Sum.inr a, rfl⟩).trans_lt hz⟩⟩
  obtain ⟨s, hs, hs0⟩ := Nat.exists_strictMono' z
  have hsz : ∀ k, z ≤ s k := fun k => hs0 ▸ hs.monotone (Nat.zero_le k)
  have hmono : ∀ S : A → Ω, (∀ a, S a < z) → (∀ a b, T a < T b → S a < S b) →
      StrictMono (fun k : Fin 6 => if hk : k.val < u.card then S (a ⟨k, hk⟩) else s k) := by
    intro S hS1 hS2 k k' hkk'
    have hkk'' : k.val < k'.val := hkk'
    dsimp only
    split_ifs with h1 h2 h2
    · refine hS2 _ _ ?_
      rw [ha, ha]
      exact o₀.strictMono hkk''
    · exact (hS1 _).trans_le (hsz _)
    · omega
    · exact hs hkk''
  have hidx : ∀ b : A, ∃ k : Fin u.card, o₀ k = T b := by
    intro b
    have : T b ∈ Set.range o₀ := by
      rw [Finset.range_orderEmbOfFin]
      simp [u]
    exact this
  choose e he using hidx
  have hTe : ∀ b, T (a (e b)) = T b := fun b => by rw [ha, he]
  refine ⟨OrderEmbedding.ofStrictMono _ (hmono T (fun a => (hz a).1) fun a b h => h),
    OrderEmbedding.ofStrictMono _ (hmono T' (fun a => (hz a).2) fun a b hab => (h a b).1 hab),
    fun b => ⟨e b, (e b).2.trans_le hu⟩, fun b => ?_, fun b => ?_⟩
  · simp [hTe]
  · simp [heq _ _ (hTe b)]

/-- A function of pairs of finite sets that depends only on the positions of the two sets in an
increasing sequence of length six depends only on the order pattern of the two sets. -/
theorem pattern {Ω C : Type*} [LinearOrder Ω] [NoMaxOrder Ω] [Nonempty Ω]
    (c : Finset Ω → Finset Ω → C)
    (hc : ∀ (o o' : Fin 6 ↪o Ω) (e e' : Finset (Fin 6)),
      c (e.map o.toEmbedding) (e'.map o.toEmbedding) =
        c (e.map o'.toEmbedding) (e'.map o'.toEmbedding))
    {n m : ℕ} (hn : n ≤ 3) (hm : m ≤ 3) {t t' : Fin n → Ω} {r r' : Fin m → Ω}
    (ht : StrictMono t) (ht' : StrictMono t') (hr : StrictMono r) (hr' : StrictMono r')
    (h1 : ∀ i j, t i < r j ↔ t' i < r' j) (h2 : ∀ i j, r j < t i ↔ r' j < t' i) :
    c (Finset.univ.image t) (Finset.univ.image r) =
      c (Finset.univ.image t') (Finset.univ.image r') := by
  obtain ⟨o, o', e, he, he'⟩ := exists_common_index (A := Fin n ⊕ Fin m)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (Sum.elim t r) (Sum.elim t' r') (by
      rintro (i | i) (j | j)
      · simp only [Sum.elim_inl, ht.lt_iff_lt, ht'.lt_iff_lt]
      · exact h1 i j
      · exact h2 j i
      · simp only [Sum.elim_inr, hr.lt_iff_lt, hr'.lt_iff_lt])
  have himg : ∀ {p : ℕ} (f : Fin p → Ω) (g : Fin p → Fin 6) (o : Fin 6 ↪o Ω),
      (∀ i, o (g i) = f i) → (Finset.univ.image g).map o.toEmbedding = Finset.univ.image f := by
    intro p f g o h
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => h i
  have := hc o o' (Finset.univ.image fun i => e (Sum.inl i)) (Finset.univ.image fun i => e (Sum.inr i))
  rwa [himg t _ o fun i => he (Sum.inl i), himg r _ o fun i => he (Sum.inr i),
    himg t' _ o' fun i => he' (Sum.inl i), himg r' _ o' fun i => he' (Sum.inr i)] at this

/-! ### B5. Essential coordinates -/

section Essential

variable {Ω I B : Type*} [LinearOrder Ω]

/-- The order pattern of `(t, r)` determines which bits of `t` and `r` are equal. -/
def PatternInv (x : (n : ℕ) → (Fin n → Ω) → I → B) : Prop :=
  ∀ {n m : ℕ}, n ≤ 3 → m ≤ 3 → ∀ {t t' : Fin n → Ω} {r r' : Fin m → Ω},
    StrictMono t → StrictMono t' → StrictMono r → StrictMono r' →
    (∀ i j, t i < r j ↔ t' i < r' j) → (∀ i j, r j < t i ↔ r' j < t' i) →
    ∀ j j', x n t j = x m r j' ↔ x n t' j = x m r' j'

/-- The coordinate `k` is inessential for the term `(n, j)`. -/
def Iness (x : (n : ℕ) → (Fin n → Ω) → I → B) (n : ℕ) (j : I) (k : Fin n) : Prop :=
  ∀ t t' : Fin n → Ω, StrictMono t → StrictMono t' → (∀ i, i ≠ k → t i = t' i) → x n t j = x n t' j

open Classical in
/-- The set of the essential coordinates of the term `(n, j)`. -/
noncomputable def ess (x : (n : ℕ) → (Fin n → Ω) → I → B) (n : ℕ) (j : I) : Finset (Fin n) :=
  Finset.univ.filter fun k => ¬ Iness x n j k

theorem mem_ess {x : (n : ℕ) → (Fin n → Ω) → I → B} {n : ℕ} {j : I} {k : Fin n} :
    k ∈ ess x n j ↔ ¬ Iness x n j k := by
  simp [ess]

theorem lt_iff_of_agree {n : ℕ} {t t' : Fin n → Ω} (ht : StrictMono t) (ht' : StrictMono t')
    {k : Fin n} (h : ∀ i, i ≠ k → t i = t' i) (hk : t k < t' k) (i j : Fin n) :
    (t i < t' j ↔ i < j ∨ (i = k ∧ j = k)) ∧ (t' j < t i ↔ j < i) := by
  by_cases hj : j = k
  · subst hj
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := (ht hij).trans hk
      exact ⟨iff_of_true this (Or.inl hij), iff_of_false this.not_gt hij.not_gt⟩
    · simp [hk, hk.le]
    · have : t' j < t i := by
        rw [h i hij.ne']
        exact ht' hij
      refine ⟨iff_of_false this.not_gt ?_, iff_of_true this hij⟩
      rintro (h1 | ⟨h1, -⟩)
      · exact h1.not_gt hij
      · exact hij.ne' h1
  · rw [← h j hj]
    simp [ht.lt_iff_lt, hj]

/-- One pair of functions that differ exactly at `k` and give the same bit is enough for `k` to be
inessential. -/
theorem iness_of_eq {x : (n : ℕ) → (Fin n → Ω) → I → B} (hx : PatternInv x) {n : ℕ} (hn : n ≤ 3)
    {j : I} {k : Fin n} {t t' : Fin n → Ω} (ht : StrictMono t) (ht' : StrictMono t')
    (h : ∀ i, i ≠ k → t i = t' i) (hk : t k ≠ t' k) (heq : x n t j = x n t' j) :
    Iness x n j k := by
  have key : ∀ {t t' s s' : Fin n → Ω}, StrictMono t → StrictMono t' → StrictMono s →
      StrictMono s' → (∀ i, i ≠ k → t i = t' i) → (∀ i, i ≠ k → s i = s' i) → t k < t' k →
      s k < s' k → x n t j = x n t' j → x n s j = x n s' j := by
    intro t t' s s' ht ht' hs hs' h1 h2 h3 h4 h5
    refine (hx hn hn ht hs ht' hs' (fun i j => ?_) (fun i j => ?_) j j).1 h5
    · rw [(lt_iff_of_agree ht ht' h1 h3 i j).1, (lt_iff_of_agree hs hs' h2 h4 i j).1]
    · rw [(lt_iff_of_agree ht ht' h1 h3 i j).2, (lt_iff_of_agree hs hs' h2 h4 i j).2]
  intro s s' hs hs' hss
  have h' : ∀ i, i ≠ k → t' i = t i := fun i hi => (h i hi).symm
  have hss' : ∀ i, i ≠ k → s' i = s i := fun i hi => (hss i hi).symm
  rcases lt_trichotomy (s k) (s' k) with h1 | h1 | h1
  · rcases lt_or_gt_of_ne hk with h2 | h2
    · exact key ht ht' hs hs' h hss h2 h1 heq
    · exact key ht' ht hs hs' h' hss h2 h1 heq.symm
  · have : s = s' := by
      funext i
      by_cases hi : i = k
      · rw [hi, h1]
      · exact hss i hi
    rw [this]
  · symm
    rcases lt_or_gt_of_ne hk with h2 | h2
    · exact key ht ht' hs' hs h hss' h2 h1 heq
    · exact key ht' ht hs' hs h' hss' h2 h1 heq.symm

/-- **Claim A.** The bit depends only on the essential coordinates. -/
theorem eq_of_agree_ess {x : (n : ℕ) → (Fin n → Ω) → I → B} {n : ℕ} {j : I} {t t' : Fin n → Ω}
    (ht : StrictMono t) (ht' : StrictMono t') (h : ∀ k ∈ ess x n j, t k = t' k) :
    x n t j = x n t' j := by
  -- it suffices to treat the case `t ≤ t'`
  have key : ∀ {t t' : Fin n → Ω}, StrictMono t → StrictMono t' → (∀ k, t k ≤ t' k) →
      (∀ k ∈ ess x n j, t k = t' k) → x n t j = x n t' j := by
    intro t t' ht ht' hle h
    let f : ℕ → Fin n → Ω := fun a i => if i.val < a then t i else t' i
    have hf : ∀ a, StrictMono (f a) := by
      intro a i i' hii'
      have : i.val < i'.val := hii'
      simp only [f]
      split_ifs with h1 h2 h2
      · exact ht hii'
      · exact (ht hii').trans_le (hle i')
      · omega
      · exact ht' hii'
    have hstep : ∀ a, x n (f (a + 1)) j = x n (f a) j := by
      intro a
      by_cases ha : a < n
      · by_cases hk : (⟨a, ha⟩ : Fin n) ∈ ess x n j
        · have : f (a + 1) = f a := by
            funext i
            simp only [f]
            rcases lt_trichotomy i.val a with h1 | h1 | h1
            · rw [ite_eq_left (by omega), ite_eq_left h1]
            · have : i = ⟨a, ha⟩ := Fin.ext h1
              rw [ite_eq_left (by omega), ite_eq_right (by omega), this, h _ hk]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [this]
        · have hin : Iness x n j ⟨a, ha⟩ := not_not.1 fun h => hk (mem_ess.2 h)
          refine hin _ _ (hf _) (hf _) fun i hi => ?_
          have : i.val ≠ a := fun h => hi (Fin.ext h)
          simp only [f]
          split_ifs <;> first | rfl | omega
      · have : f (a + 1) = f a := by
          funext i
          simp only [f]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [this]
    have hall : ∀ a, x n (f a) j = x n (f 0) j := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => rw [hstep, ih]
    have h0 : f 0 = t' := by
      funext i
      simp [f]
    have hn : f n = t := by
      funext i
      simp [f]
    rw [← hn, hall n, h0]
  have hmax : StrictMono (fun i => max (t i) (t' i)) := fun i j hij => max_lt_max (ht hij) (ht' hij)
  rw [key ht hmax (fun k => le_max_left _ _) (fun k hk => by simp [h k hk]),
    key ht' hmax (fun k => le_max_right _ _) (fun k hk => by simp [h k hk])]

/-- **Claim B**, one inclusion. -/
theorem image_ess_subset [NoMaxOrder Ω] [Nonempty Ω] {x : (n : ℕ) → (Fin n → Ω) → I → B}
    (hx : PatternInv x) {n m : ℕ} (hn : n ≤ 3) (hm : m ≤ 3) {j j' : I} {t : Fin n → Ω}
    {r : Fin m → Ω} (ht : StrictMono t) (hr : StrictMono r) (h : x n t j = x m r j') :
    (ess x n j).image t ⊆ (ess x m j').image r := by
  intro z hz
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
  by_contra hcon
  apply mem_ess.1 hk
  obtain ⟨e, he⟩ := Nat.exists_strictMono Ω
  let u : Finset Ω := Finset.univ.image t ∪ Finset.univ.image r
  have htu : ∀ i, t i ∈ u := fun i => by simp [u]
  have hru : ∀ i, r i ∈ u := fun i => by simp [u]
  let ρ : Ω → ℕ := fun w => (u.filter (· < w)).card
  have hρ : ∀ {w w'}, w ∈ u → w < w' → ρ w < ρ w' := by
    intro w w' hw hww'
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨w, ?_, ?_⟩)
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.trans hww'⟩
    · simp [hw, hww']
    · simp
  -- two maps that differ only at `t k`
  let σ : Bool → Ω → Ω := fun b w => e (if b = false ∧ w = t k then 2 * ρ w else 2 * ρ w + 1)
  have hσ : ∀ b, ∀ w ∈ u, ∀ w' ∈ u, (w < w' ↔ σ b w < σ b w') := by
    intro b
    have hlt : ∀ w ∈ u, ∀ w' ∈ u, w < w' → σ b w < σ b w' := by
      intro w hw w' _ hww'
      have := hρ hw hww'
      apply he
      split_ifs <;> omega
    intro w hw w' hw'
    refine ⟨hlt w hw w' hw', fun h => ?_⟩
    rcases lt_trichotomy w w' with h1 | h1 | h1
    · exact h1
    · subst h1
      exact absurd h (lt_irrefl _)
    · exact absurd h (hlt w' hw' w hw h1).not_gt
  have hσt : ∀ b, StrictMono (σ b ∘ t) := fun b i i' h => (hσ b _ (htu i) _ (htu i')).1 (ht h)
  have hσr : ∀ b, StrictMono (σ b ∘ r) := fun b i i' h => (hσ b _ (hru i) _ (hru i')).1 (hr h)
  have heqσ : ∀ b, x n (σ b ∘ t) j = x m (σ b ∘ r) j' := fun b =>
    (hx hn hm ht (hσt b) hr (hσr b) (fun i i' => hσ b _ (htu i) _ (hru i'))
      (fun i i' => hσ b _ (hru i') _ (htu i)) j j').1 h
  have hdiff : ∀ w, w ≠ t k → σ false w = σ true w := by
    intro w hw
    simp [σ, hw]
  have hr01 : x m (σ false ∘ r) j' = x m (σ true ∘ r) j' := by
    by_cases hz : ∃ l, r l = t k
    · obtain ⟨l, hl⟩ := hz
      have hin : Iness x m j' l := by
        by_contra hcon'
        exact hcon (Finset.mem_image.2 ⟨l, mem_ess.2 hcon', hl⟩)
      exact hin _ _ (hσr _) (hσr _) fun i hi =>
        hdiff _ fun h => hi (hr.injective (h.trans hl.symm))
    · push Not at hz
      have : σ false ∘ r = σ true ∘ r := funext fun i => hdiff _ (hz i)
      rw [this]
  refine iness_of_eq hx hn (hσt false) (hσt true)
    (fun i hi => hdiff _ fun h => hi (ht.injective h)) ?_
    ((heqσ false).trans (hr01.trans (heqσ true).symm))
  refine he.injective.ne ?_
  simp

/-- **Claim B.** The bit determines the values at the essential coordinates. -/
theorem image_ess_eq [NoMaxOrder Ω] [Nonempty Ω] {x : (n : ℕ) → (Fin n → Ω) → I → B}
    (hx : PatternInv x) {n m : ℕ} (hn : n ≤ 3) (hm : m ≤ 3) {j j' : I} {t : Fin n → Ω}
    {r : Fin m → Ω} (ht : StrictMono t) (hr : StrictMono r) (h : x n t j = x m r j') :
    (ess x n j).image t = (ess x m j').image r :=
  (image_ess_subset hx hn hm ht hr h).antisymm (image_ess_subset hx hm hn hr ht h.symm)

end Essential

/-! ### B6. The new frame -/

section Templates

variable {W' : Type*} [LinearOrder W']

/-- The copy of `W'` in `W' ×ₗ Fin 4`. -/
def top (ξ : W') : W' ×ₗ Fin 4 := toLex (ξ, 3)

theorem top_strictMono : StrictMono (top : W' → W' ×ₗ Fin 4) := fun a b h => by
  rw [top, top, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

/-- The map `ℕ ×ₗ Fin 4 → W' ×ₗ Fin 4` given by a sequence in `W'`. -/
def lft (s : ℕ → W') (a : ℕ ×ₗ Fin 4) : W' ×ₗ Fin 4 := toLex (s (ofLex a).1, (ofLex a).2)

theorem lft_strictMono {s : ℕ → W'} (hs : StrictMono s) : StrictMono (lft s) := fun a b h => by
  rw [Prod.Lex.lt_iff] at h
  rw [lft, lft, Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (hs h)
  · exact Or.inr ⟨congrArg s h1, h2⟩

/-- The template of a term with set `d` of essential coordinates: the `j`-th essential coordinate is
put at `(j, 3)`, and the inessential ones in the gaps. -/
def tmpl {n : ℕ} (d : Finset (Fin n)) (k : Fin n) : ℕ ×ₗ Fin 4 :=
  toLex ((d.filter (· < k)).card, if k ∈ d then 3 else Fin.ofNat 4 k)

theorem rank_lt {n : ℕ} {d : Finset (Fin n)} {k k' : Fin n} (h : k < k') (hk : k ∈ d) :
    (d.filter (· < k)).card < (d.filter (· < k')).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨k, ?_, ?_⟩)
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans h⟩
  · simp [hk, h]
  · simp

theorem tmpl_strictMono {n : ℕ} (hn : n ≤ 3) (d : Finset (Fin n)) : StrictMono (tmpl d) := by
  intro k k' h
  have hlt : k.val < k'.val := h
  have hk' := k'.isLt
  rw [tmpl, tmpl, Prod.Lex.toLex_lt_toLex]
  by_cases hk : k ∈ d
  · exact Or.inl (rank_lt h hk)
  · have hle : (d.filter (· < k)).card ≤ (d.filter (· < k')).card := by
      refine Finset.card_le_card fun a ha => ?_
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.trans h⟩
    rcases hle.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      simp only [hk, ite_false]
      rw [Fin.lt_def]
      split_ifs
      · simp only [Fin.val_ofNat]
        change k.val % 4 < 3
        omega
      · simp only [Fin.val_ofNat]
        omega

/-- The essential coordinates of a template are the first `d.card` points of the copy of `W'`. -/
theorem image_tmpl {n : ℕ} (hn : n ≤ 3) (d : Finset (Fin n)) {s : ℕ → W'} (hs : StrictMono s) :
    d.image (lft s ∘ tmpl d) = ((Finset.range d.card).image s).image top := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_image.2 ⟨s (d.filter (· < k)).card, Finset.mem_image.2
      ⟨_, Finset.mem_range.2 ?_, rfl⟩, ?_⟩
    · exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
        ⟨k, hk, by simp⟩)
    · simp [top, lft, tmpl, hk]
  · rw [Finset.card_image_of_injective _ ((lft_strictMono hs).comp (tmpl_strictMono hn d)).injective,
      Finset.card_image_of_injective _ top_strictMono.injective,
      Finset.card_image_of_injective _ hs.injective, Finset.card_range]

/-- Every finite set is an initial segment of the range of an increasing sequence. -/
theorem exists_ext [NoMaxOrder W'] [Nonempty W'] (u : Finset W') :
    ∃ s : ℕ → W', StrictMono s ∧ (Finset.range u.card).image s = u := by
  obtain ⟨z, hz⟩ : ∃ z, ∀ a ∈ u, a < z := by
    obtain ⟨z₀, hz₀⟩ := u.finite_toSet.bddAbove
    obtain ⟨z, hz⟩ := exists_gt z₀
    exact ⟨z, fun a ha => (hz₀ ha).trans_lt hz⟩
  obtain ⟨e, he, he0⟩ := Nat.exists_strictMono' z
  have hez : ∀ k, z ≤ e k := fun k => he0 ▸ he.monotone (Nat.zero_le k)
  have hs : StrictMono fun k => if h : k < u.card then u.orderEmbOfFin rfl ⟨k, h⟩ else e k := by
    intro k k' h
    dsimp only
    split_ifs with h1 h2 h2
    · exact (u.orderEmbOfFin rfl).strictMono h
    · exact (hz _ (u.orderEmbOfFin_mem rfl _)).trans_le (hez _)
    · omega
    · exact he h
  refine ⟨_, hs, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_range] at hk
    simp only [hk, dite_eq_left]
    exact u.orderEmbOfFin_mem rfl _
  · rw [Finset.card_image_of_injective _ hs.injective, Finset.card_range]

/-- Two increasing functions with the same image of `d` agree on `d`. -/
theorem agree_of_image_eq {Ω : Type*} [LinearOrder Ω] {n : ℕ} {d : Finset (Fin n)}
    {t t' : Fin n → Ω} (ht : StrictMono t) (ht' : StrictMono t') (h : d.image t = d.image t') :
    ∀ k ∈ d, t k = t' k := by
  have hcard : (d.image t).card = d.card := Finset.card_image_of_injective _ ht.injective
  have h1 := Finset.orderEmbOfFin_unique hcard (f := t ∘ d.orderEmbOfFin rfl)
    (fun i => Finset.mem_image_of_mem _ (d.orderEmbOfFin_mem rfl i))
    (ht.comp (d.orderEmbOfFin rfl).strictMono)
  have h2 := Finset.orderEmbOfFin_unique hcard (f := t' ∘ d.orderEmbOfFin rfl)
    (fun i => h ▸ Finset.mem_image_of_mem _ (d.orderEmbOfFin_mem rfl i))
    (ht'.comp (d.orderEmbOfFin rfl).strictMono)
  intro k hk
  have hk' : k ∈ Set.range (d.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hk
  obtain ⟨i, rfl⟩ := hk'
  exact congrFun (h1.trans h2.symm) i

end Templates

/-- A system of representatives, indexed by `L`, for the fibres of a function with `#L` values. -/
theorem exists_rep {S B L : Type u} (f : S → B) (h : #(range f) = #L) :
    ∃ rep : L → S, Function.Injective (f ∘ rep) ∧ ∀ s, ∃ a, f (rep a) = f s := by
  obtain ⟨e⟩ := Cardinal.eq.1 h
  choose g hg using fun b : range f => b.2
  refine ⟨fun a => g (e.symm a), ?_, fun s => ⟨e ⟨f s, mem_range_self s⟩, by simp [hg]⟩⟩
  intro a a' h
  simp only [Function.comp, hg] at h
  exact e.symm.injective (Subtype.ext h)

/-- **The new frame**, in abstract form. `x n t j` is the bit of the term `(n, j)` at `t`, and the
terms `old a` are the bits of the given frame. The bits of the new frame are the terms, up to
equality, indexed by their essential coordinates. -/
theorem exists_newFrame {W' L I B : Type u} [LinearOrder W'] [NoMaxOrder W'] [Nonempty W']
    (hω : ℵ₀ ≤ #L) (hI : #I ≤ #L) (x : (n : ℕ) → (Fin n → W' ×ₗ Fin 4) → I → B)
    (hx : PatternInv x) (old : L → I)
    (hold : ∀ {n : ℕ}, n ≤ 3 → ∀ {t t' : Fin n → W' ×ₗ Fin 4}, StrictMono t → StrictMono t' →
      ∀ a a', x n t (old a) = x n t' (old a') → t = t' ∧ a = a') :
    ∃ (pt' : Finset W' → L → B) (i : ℕ → L → L) (A : ℕ → I → L),
      IsFrame pt' ∧ (∀ n, Function.Injective (i n)) ∧
      (∀ n ≤ 3, ∀ (j : I) (t : Fin n → W'), StrictMono t →
        x n (top ∘ t) j = pt' ((ess x n j).image t) (A n j)) ∧
      ∀ n ≤ 3, ∀ a, ess x n (old a) = Finset.univ ∧ A n (old a) = i n a := by
  obtain ⟨a₀⟩ : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le hω).ne'
  -- all coordinates of the old terms are essential
  have hess : ∀ n ≤ 3, ∀ a, ess x n (old a) = Finset.univ := by
    intro n hn a
    refine Finset.eq_univ_of_forall fun k => mem_ess.2 fun hk => ?_
    obtain ⟨e, he⟩ := Nat.exists_strictMono (W' ×ₗ Fin 4)
    have ht : StrictMono fun i : Fin n => e (2 * i.val + 1) := fun i i' h => by
      have : i.val < i'.val := h
      exact he (by omega)
    have ht' : StrictMono fun i : Fin n => e (if i = k then 2 * i.val else 2 * i.val + 1) :=
      fun i i' h => by
        have : i.val < i'.val := h
        refine he ?_
        split_ifs <;> omega
    have h := (hold hn ht ht' a a (hk _ _ ht ht' fun i hi => by simp [hi])).1
    have h' := he.injective (congrFun h k)
    simp at h'
  -- the terms, and their values at an increasing sequence
  let Tm : Type u := Fin 4 × I
  let val : Tm → (ℕ → W') → B := fun T s => x T.1.val (lft s ∘ tmpl (ess x T.1.val T.2)) T.2
  have hT3 : ∀ T : Tm, T.1.val ≤ 3 := fun T => by
    have := T.1.isLt
    omega
  have hmono : ∀ (T : Tm) {s : ℕ → W'}, StrictMono s →
      StrictMono (lft s ∘ tmpl (ess x T.1.val T.2)) := fun T s hs =>
    (lft_strictMono hs).comp (tmpl_strictMono (hT3 T) _)
  have hval : ∀ (T T' : Tm) {s s' : ℕ → W'}, StrictMono s → StrictMono s' →
      (val T s = val T' s ↔ val T s' = val T' s') := by
    intro T T' s s' hs hs'
    refine hx (hT3 T) (hT3 T') (hmono T hs) (hmono T hs') (hmono T' hs) (hmono T' hs')
      (fun i j => ?_) (fun i j => ?_) _ _
    · simp only [Function.comp, (lft_strictMono hs).lt_iff_lt, (lft_strictMono hs').lt_iff_lt]
    · simp only [Function.comp, (lft_strictMono hs).lt_iff_lt, (lft_strictMono hs').lt_iff_lt]
  obtain ⟨s₀, hs₀⟩ := Nat.exists_strictMono W'
  -- representatives for the terms of arity `m`
  have hrep : ∀ m, ∃ rep : L → Tm, m ≤ 3 →
      (∀ a, (ess x (rep a).1.val (rep a).2).card = m) ∧
      Function.Injective (fun a => val (rep a) s₀) ∧
      ∀ T : Tm, (ess x T.1.val T.2).card = m → ∃ a, val (rep a) s₀ = val T s₀ := by
    intro m
    by_cases hm : m ≤ 3
    swap
    · exact ⟨fun _ => (0, old a₀), fun h => absurd h hm⟩
    let f : {T : Tm // (ess x T.1.val T.2).card = m} → B := fun T => val T.1 s₀
    have hf : #(range f) = #L := by
      refine le_antisymm ?_ ?_
      · refine mk_range_le.trans ((mk_subtype_le _).trans ?_)
        rw [mk_prod]
        refine mul_le_of_le hω ?_ (by simpa using hI)
        exact (lift_lt_aleph0.2 (lt_aleph0_of_finite _)).le.trans hω
      · have hold' : ∀ a : L, (ess x m (old a)).card = m := fun a => by
          rw [hess m hm a, Finset.card_univ, Fintype.card_fin]
        let o : L → {T : Tm // (ess x T.1.val T.2).card = m} := fun a =>
          ⟨(⟨m, by omega⟩, old a), hold' a⟩
        refine mk_le_of_injective (f := fun a => (⟨f (o a), mem_range_self _⟩ : range f)) ?_
        intro a a' h
        have h' : f (o a) = f (o a') := congrArg Subtype.val h
        exact (hold hm (hmono (o a).1 hs₀) (hmono (o a').1 hs₀) a a' h').2
    obtain ⟨rep, h1, h2⟩ := exists_rep f hf
    exact ⟨fun a => (rep a).1, fun _ => ⟨fun a => (rep a).2, h1, fun T hT => h2 ⟨T, hT⟩⟩⟩
  choose rep hrep using hrep
  choose ext hext hext' using exists_ext (W' := W')
  have hA : ∀ n j, ∃ a, n ≤ 3 →
      val (rep (ess x n j).card a) s₀ = x n (lft s₀ ∘ tmpl (ess x n j)) j := by
    intro n j
    by_cases hn : n ≤ 3
    · have hm : (ess x n j).card ≤ 3 := (Finset.card_le_univ _).trans (by simpa using hn)
      obtain ⟨a, ha⟩ := (hrep _ hm).2.2 (⟨n, by omega⟩, j) rfl
      exact ⟨a, fun _ => ha⟩
    · exact ⟨a₀, fun h => absurd h hn⟩
  choose A hA using hA
  have himg : ∀ (T : Tm) (u : Finset W'), (ess x T.1.val T.2).card = u.card →
      (ess x T.1.val T.2).image (lft (ext u) ∘ tmpl (ess x T.1.val T.2)) = u.image top := by
    intro T u h
    rw [image_tmpl (hT3 T) _ (hext u), h, hext' u]
  refine ⟨fun u a => val (rep u.card a) (ext u), fun n a => if n ≤ 3 then A n (old a) else a, A,
    ?_, ?_, ?_, ?_⟩
  · -- the new bits are pairwise different
    intro u u' a a' hu hu' h
    have h1 := image_ess_eq hx (hT3 _) (hT3 _) (hmono (rep u.card a) (hext u))
      (hmono (rep u'.card a') (hext u')) h
    rw [himg _ u ((hrep _ hu).1 a), himg _ u' ((hrep _ hu').1 a')] at h1
    have h2 : u = u' := Finset.image_injective top_strictMono.injective h1
    subst h2
    exact ⟨rfl, (hrep _ hu).2.1 ((hval _ _ (hext u) hs₀).1 h)⟩
  · intro n a a' h
    by_cases hn : n ≤ 3
    · simp only [hn, ite_true] at h
      have h1 := hA n (old a) hn
      have h2 := hA n (old a') hn
      rw [hess n hn] at h1 h2
      rw [h, h2] at h1
      have hm := (lft_strictMono hs₀).comp (tmpl_strictMono hn Finset.univ)
      exact (hold hn hm hm a' a h1).2.symm
    · simpa [hn] using h
  · intro n hn j t ht
    let T : Tm := (⟨n, by omega⟩, j)
    let u : Finset W' := (ess x n j).image t
    have hc : u.card = (ess x n j).card := Finset.card_image_of_injective _ ht.injective
    have h1 : val (rep u.card (A n j)) s₀ = val T s₀ := by
      rw [hc]
      exact hA n j hn
    refine Eq.trans ?_ ((hval _ _ hs₀ (hext u)).1 h1).symm
    refine eq_of_agree_ess (top_strictMono.comp ht) (hmono T (hext u))
      (agree_of_image_eq (top_strictMono.comp ht) (hmono T (hext u)) ?_)
    refine Eq.trans ?_ (himg T u hc.symm).symm
    rw [Finset.image_image]
  · intro n hn a
    exact ⟨hess n hn a, by simp [hn]⟩

/-! ### B7. Capturing -/

/-- The number of colours. -/
theorem mk_colours_le {L : Type u} (hω : ℵ₀ ≤ #L) :
    #(Set (L × L × Set (L ⊕ L) × Set (L ⊕ L)) × Set ((L ⊕ L) × (L ⊕ L))) ≤
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #L) := by
  have hI : #(L ⊕ L) = #L := by rw [mk_sum, lift_id, add_eq_self hω]
  have h1 : #L ≤ (2 : Cardinal.{u}) ^ #L := (cantor _).le
  have h1' : ℵ₀ ≤ (2 : Cardinal.{u}) ^ #L := hω.trans h1
  have hS : #(Set (L ⊕ L)) = (2 : Cardinal.{u}) ^ #L := by rw [mk_set, hI]
  have h2' : ℵ₀ ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #L) := h1'.trans (cantor _).le
  rw [mk_prod, lift_id, lift_id]
  refine mul_le_of_le h2' ?_ ?_
  · rw [mk_set]
    refine power_le_power_left two_ne_zero ?_
    simp only [mk_prod, lift_id, hS]
    exact mul_le_of_le h1' h1 (mul_le_of_le h1' h1 (mul_le_of_le h1' le_rfl le_rfl))
  · rw [mk_set]
    refine power_le_power_left two_ne_zero ?_
    simp only [mk_prod, lift_id, hI]
    exact mul_le_of_le h1' h1 h1

/-- An infinite linear order with small proper initial segments has no largest element. -/
theorem noMaxOrder_of_small {W' : Type u} [LinearOrder W'] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hW' : #W' = κ) (hWi : ∀ a : W', #(Iio a) < κ) : NoMaxOrder W' := by
  refine ⟨fun a => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : #(Iic a) < κ := by
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt (add_lt_of_lt hκ (hWi _) (one_lt_aleph0.trans_le hκ))
  have h2 : Iic a = Set.univ := eq_univ_of_forall hcon
  rw [h2, mk_univ, hW'] at h1
  exact lt_irrefl _ h1

/-- The union of a condition `p` and an extension `r` of a restriction of `p`. -/
theorem exists_union {B : Type u} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (p r : Cond B c)
    (h : ∀ b ∈ p.dom, b ∈ r.dom → (r.val b ↔ p.val b)) : ∃ q, q ≤ p ∧ q ≤ r := by
  refine ⟨⟨p.dom ∪ r.dom, (mk_union_le _ _).trans_lt (add_lt_of_lt hc p.small r.small),
    fun b => (b ∈ r.dom ∧ r.val b) ∨ (b ∉ r.dom ∧ p.val b)⟩, ⟨subset_union_left, ?_⟩,
    ⟨subset_union_right, ?_⟩⟩
  · intro b hb
    by_cases hr : b ∈ r.dom
    · simp [hr, h b hb hr]
    · simp [hr]
  · intro b hb
    simp [hb]

/-- Replacing `y` by a point `w` in the same position. -/
theorem replace_strictMonoOn {W' : Type u} [LinearOrder W'] {y w : W'} {t : Finset W'}
    (hw : SamePos (t : Set W') w y) :
    ∀ a ∈ insert y t, ∀ b ∈ insert y t, a < b →
      (if a = y then w else a) < (if b = y then w else b) := by
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  by_cases h1 : a = y
  · subst h1
    have h2 : b ≠ a := hab.ne'
    have hb' : b ∈ t := hb.resolve_left h2
    simp only [h2, ite_true, ite_false]
    have h3 := hw.2 b hb'
    have h4 : b ≠ w := fun h => hw.1 (h ▸ Finset.mem_coe.2 hb')
    exact lt_of_le_of_ne (not_lt.1 fun h => (h3.1 h).not_gt hab) h4.symm
  · have ha' : a ∈ t := ha.resolve_left h1
    by_cases h2 : b = y
    · subst h2
      simp only [h1, ite_true, ite_false]
      exact (hw.2 a ha').2 hab
    · simpa only [h1, h2, ite_false] using hab

/-- If `q` decides the bits `x' j` in the same way as `x j`, and the two parametrisations have the
same coincidences, then `q` extends the copy of a condition that it extends. -/
theorem le_condOf {B I : Type u} {c : Cardinal.{u}} {x x' : I → B} {s : Set I} {hs : #s < c}
    {s' : Set I} {r q : Cond B c} (hr : r ≤ condOf x s hs s') (hq : q ≤ r)
    (h : ∀ j ∈ s, x' j ∈ q.dom ∧ (q.val (x' j) ↔ q.val (x j)))
    (heq : ∀ i j, x i = x j ↔ x' i = x' j) : q ≤ condOf x' s hs s' := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact (h j hj).1
  · rintro _ ⟨j, hj, rfl⟩
    have hjr : x j ∈ r.dom := hr.1 ⟨j, hj, rfl⟩
    rw [(h j hj).2, hq.2 _ hjr, hr.2 _ ⟨j, hj, rfl⟩]
    constructor
    · rintro ⟨i, hi, hi', hij⟩
      exact ⟨i, hi, hi', (heq i j).1 hij⟩
    · rintro ⟨i, hi, hi', hij⟩
      exact ⟨i, hi, hi', (heq i j).2 hij⟩

theorem image_orderEmbOfFin {W' : Type*} [LinearOrder W'] (v : Finset W') :
    Finset.univ.image (v.orderEmbOfFin rfl) = v := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

end Frames

open Frames

/-! ### Part B: capturing -/

/-- In `V₀`: after shrinking, a given function of `V₀[g]` is captured. -/
theorem forces_captures {W W' L B : Type u} [LinearOrder W] [WellFoundedLT W]
    [LinearOrder W'] [WellFoundedLT W'] [LinearOrder L] [WellFoundedLT L]
    (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    (hLs : ∀ c < #L, 2 ^ c < #L)
    {ν : Cardinal.{u}} (hν : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #L) ≤ ν)
    (hW : Order.succ (expn ν 5) ≤ #W)
    (hW' : #W' = Order.succ ν) (hWi : ∀ a : W', #(Iio a) < #W')
    (pt : Finset W → L → B) (hpt : IsFrame pt) (Fd : Finset W → L → PName (Cond B #L) L) :
    ∃ (g : W' ↪o W) (pt' : Finset W' → L → B) (i : ℕ → L → L),
      IsFrame pt' ∧ (∀ n, Function.Injective (i n)) ∧
      (∀ v : Finset W', v.card ≤ 3 → ∀ x, pt (v.map g.toEmbedding) x = pt' v (i v.card x)) ∧
      ForcesCaptures pt' (fun t a => Fd (t.map g.toEmbedding) a) := by
  have hνω : ℵ₀ ≤ ν := hω.le.trans ((cantor _).le.trans ((cantor _).le.trans hν))
  have hsω : ℵ₀ ≤ Order.succ ν := hνω.trans (Order.le_succ ν)
  have hWi' : ∀ a : W', #(Iio a) < Order.succ ν := fun a => hW' ▸ hWi a
  have hne : Nonempty W' := mk_ne_zero_iff.1 (hW' ▸ (aleph0_pos.trans_le hsω).ne')
  have hmax : NoMaxOrder W' := noMaxOrder_of_small hsω hW' hWi'
  -- the terms for each finite set `t`
  choose x hx0 hx using fun t : Finset W => exists_param hL hLi hLs (fun a => Fd t a) (pt t)
  -- the colours
  let N : Finset W → Set (L × L × Set (L ⊕ L) × Set (L ⊕ L)) := fun t =>
    {q | ∃ hs : #q.2.2.1 < #L, (Fd t q.1).forces (condOf (x t) q.2.2.1 hs q.2.2.2) q.2.1}
  let E : Finset W → Finset W → Set ((L ⊕ L) × (L ⊕ L)) := fun t r => {q | x t q.1 = x r q.2}
  obtain ⟨φ, hφ⟩ := exists_homog (W' := W') hνω (fun hC f => erdos_rado 5 hνω hW hC f) hWi'
    ((mk_colours_le hω.le).trans hν) (fun t r => (N t, E t r))
  -- the bits of the terms after thinning out
  let X : (n : ℕ) → (Fin n → W' ×ₗ Fin 4) → L ⊕ L → B := fun n t j =>
    x ((Finset.univ.image t).map φ.toEmbedding) j
  have hpat := @pattern (W' ×ₗ Fin 4) _ _ _ _
    (fun t r => (N (t.map φ.toEmbedding), E (t.map φ.toEmbedding) (r.map φ.toEmbedding))) hφ
  have hX : PatternInv X := by
    intro n m hn hm t t' r r' ht ht' hr hr' h1 h2 j j'
    have h := (Prod.ext_iff.1 (hpat hn hm ht ht' hr hr' h1 h2)).2
    exact Set.ext_iff.1 h (j, j')
  have hN : ∀ {n : ℕ}, n ≤ 3 → ∀ {t t' : Fin n → W' ×ₗ Fin 4}, StrictMono t → StrictMono t' →
      N ((Finset.univ.image t).map φ.toEmbedding) = N ((Finset.univ.image t').map φ.toEmbedding) := by
    intro n hn t t' ht ht'
    exact (Prod.ext_iff.1 (hpat hn hn ht ht' ht ht'
      (fun i j => by rw [ht.lt_iff_lt, ht'.lt_iff_lt])
      (fun i j => by rw [ht.lt_iff_lt, ht'.lt_iff_lt]))).1
  have hcard : ∀ {n : ℕ}, n ≤ 3 → ∀ t : Fin n → W' ×ₗ Fin 4,
      ((Finset.univ.image t).map φ.toEmbedding).card ≤ 3 := by
    intro n hn t
    rw [Finset.card_map]
    exact Finset.card_image_le.trans (by simpa using hn)
  -- the bits of the given frame are terms
  have hold : ∀ {n : ℕ}, n ≤ 3 → ∀ {t t' : Fin n → W' ×ₗ Fin 4}, StrictMono t → StrictMono t' →
      ∀ a a', X n t (Sum.inl a) = X n t' (Sum.inl a') → t = t' ∧ a = a' := by
    intro n hn t t' ht ht' a a' h
    simp only [X, hx0] at h
    obtain ⟨h1, h2⟩ := hpt _ _ _ _ (hcard hn t) (hcard hn t') h
    have h3 := Finset.map_injective _ h1
    exact ⟨funext fun k => agree_of_image_eq ht ht' h3 k (Finset.mem_univ k), h2⟩
  have hI : #(L ⊕ L) ≤ #L := by rw [mk_sum, lift_id, add_eq_self hω.le]
  obtain ⟨pt', i, A, h1, h2, h3, h4⟩ := exists_newFrame hω.le hI X hX Sum.inl hold
  let g : W' ↪o W := (OrderEmbedding.ofStrictMono top top_strictMono).trans φ
  have hg : ∀ {n : ℕ} (t : Fin n → W'), (Finset.univ.image (top ∘ t)).map φ.toEmbedding =
      (Finset.univ.image t).map g.toEmbedding := by
    intro n t
    ext w
    simp [g]
  refine ⟨g, pt', i, h1, h2, ?_, ?_⟩
  · -- the old bits are among the new ones
    intro v hv a
    have h := h3 v.card hv (Sum.inl a) (v.orderEmbOfFin rfl) (v.orderEmbOfFin rfl).strictMono
    have hv' := image_orderEmbOfFin v
    rw [(h4 _ hv a).1, (h4 _ hv a).2, hv'] at h
    rw [← h]
    simp only [X, hx0, hg, hv']
  · intro y t₀ hy ht₀ a p
    let t : Finset W' := insert y t₀
    have hn : t.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
    let f : Fin t.card → W' := t.orderEmbOfFin rfl
    have hf : StrictMono f := (t.orderEmbOfFin rfl).strictMono
    have hft : Finset.univ.image f = t := image_orderEmbOfFin t
    let T : Finset W := t.map g.toEmbedding
    have hT : (Finset.univ.image (top ∘ f)).map φ.toEmbedding = T := by rw [hg, hft]
    -- a deciding extension `r` of the restriction of `p` to the bits of `T`
    obtain ⟨r, hrp, hrd, b, hb⟩ := hx T
      ⟨p.dom ∩ range (x T), (mk_le_mk_of_subset inter_subset_left).trans_lt p.small, p.val⟩
      inter_subset_right a
    obtain ⟨q, hqp, hqr⟩ := exists_union hω.le p r fun b hb hb' => hrp.2 b ⟨hb, hrd hb'⟩
    obtain ⟨s, hs, s', hr1, hr2⟩ := exists_condOf (x T) r hrd
    have hmem : ((a, b, s, s') : L × L × Set (L ⊕ L) × Set (L ⊕ L)) ∈ N T :=
      ⟨hs, (Fd T a).mono hr2 hb⟩
    obtain ⟨d, hd⟩ := exists_bound hL hLi hs fun j : s => A t.card j
    refine ⟨q, hqp, d, fun w hw q' hq' hbits =>
      ⟨q', le_rfl, b, ?_, (Fd T a).mono (hq'.trans hqr) hb⟩⟩
    -- replace `y` by `w`
    let σ : W' → W' := fun z => if z = y then w else z
    have hσ := replace_strictMonoOn hw
    have hfmem : ∀ k, f k ∈ insert y t₀ := t.orderEmbOfFin_mem rfl
    have hf' : StrictMono (σ ∘ f) := fun k k' h => hσ _ (hfmem k) _ (hfmem k') (hf h)
    have hσy : σ y = w := by simp [σ]
    have hσt₀ : ∀ v ⊆ t₀, v.image σ = v := by
      intro v hv
      have : ∀ z ∈ v, σ z = z := fun z hz => by
        have : z ≠ y := fun h => hy (h ▸ hv hz)
        simp [σ, this]
      rw [Finset.image_congr (g := id) fun z hz => this z hz, Finset.image_id]
    have hft' : Finset.univ.image (σ ∘ f) = insert w t₀ := by
      rw [← Finset.image_image, hft, Finset.image_insert, hσy, hσt₀ _ Finset.Subset.rfl]
    let T' : Finset W := (insert w t₀).map g.toEmbedding
    have hT' : (Finset.univ.image (top ∘ (σ ∘ f))).map φ.toEmbedding = T' := by rw [hg, hft']
    have hNT : N T = N T' := by
      rw [← hT, ← hT']
      exact hN hn (top_strictMono.comp hf) (top_strictMono.comp hf')
    rw [hNT] at hmem
    obtain ⟨hs', hb'⟩ := hmem
    refine (Fd T' a).mono ?_ hb'
    refine le_condOf (x := x T) hr1 (hq'.trans hqr) ?_ ?_
    · intro j hj
      have e1 : x T j = pt' ((ess X t.card j).image f) (A t.card j) := by
        rw [← hT]
        exact h3 _ hn j f hf
      have e2 : x T' j = pt' (((ess X t.card j).image f).image σ) (A t.card j) := by
        rw [← hT', Finset.image_image]
        exact h3 _ hn j (σ ∘ f) hf'
      have hV : ∀ z ∈ (ess X t.card j).image f, z ∈ insert y t₀ := by
        intro z hz
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        exact hfmem k
      generalize (ess X t.card j).image f = V at e1 e2 hV
      by_cases hyV : y ∈ V
      · have hv : V.erase y ⊆ t₀ := fun z hz => by
          rw [Finset.mem_erase] at hz
          exact (Finset.mem_insert.1 (hV z hz.2)).resolve_left hz.1
        rw [← Finset.insert_erase hyV] at e1 e2
        rw [Finset.image_insert, hσy, hσt₀ _ hv] at e2
        obtain ⟨S, ⟨hS1, hS2⟩, -, hS4⟩ := hbits _ hv (A t.card j) (hd ⟨j, hj⟩)
        rw [e1, e2]
        exact ⟨hS1, hS2.trans hS4.symm⟩
      · have hv : V ⊆ t₀ := fun z hz =>
          (Finset.mem_insert.1 (hV z hz)).resolve_left fun h => hyV (h ▸ hz)
        rw [hσt₀ _ hv, ← e1] at e2
        rw [e2]
        exact ⟨(hq'.trans hqr).1 (hr1.1 ⟨j, hj, rfl⟩), Iff.rfl⟩
    · intro j j'
      have h := hX hn hn (top_strictMono.comp hf) (top_strictMono.comp hf')
        (top_strictMono.comp hf) (top_strictMono.comp hf')
        (fun i i' => by
          rw [(top_strictMono.comp hf).lt_iff_lt, (top_strictMono.comp hf').lt_iff_lt])
        (fun i i' => by
          rw [(top_strictMono.comp hf).lt_iff_lt, (top_strictMono.comp hf').lt_iff_lt]) j j'
      simp only [X] at h
      rwa [hT, hT'] at h

end Erdos1167
