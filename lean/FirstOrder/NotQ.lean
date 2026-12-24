import FirstOrder.Tools

/-!
# The negation of `Q` is forced

Let `P` be a partial order with a largest element, `L` a well-order and `#K ≤ 2 ^ #L`. If every condition forces `PhiW K L`, then every condition forces the first-order sentence `Q.neg`. The witnesses are `r = 2`, the set `L`, countably many colours, and the targets
`T_none = L`, `T_n = 3`.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176 Erdos1176.Force Erdos1176.Force.Fn Erdos1176.Force.Tk
open Function Set Cardinal
set_option linter.unusedSectionVars false

namespace Erdos1167.FO
open Fm PName
universe u
variable {P : Type u} [PartialOrder P] [OrderTop P] {K L : Type u}

noncomputable section

local notation:50 x " ∈[" p "] " y:51 => ForcingQuotient.AtomicData.MemF (SymmetricSystem.atomic (sys _)) p x y
local notation:50 x " ≈[" p "] " y:51 => ForcingQuotient.AtomicData.EqF (SymmetricSystem.atomic (sys _)) p x y

/-- The set of the ground model that is the target of the colour `n`. -/
def target (cL : L → ZFSet.{u}) (n : Colour.{u}) : ZFSet.{u} := n.elim (img cL univ) fun _ => ((3 : ℕ) : Ordinal.{u}).toZFSet

/-- The function `n ↦ T_n`. -/
def targetsN (cG : Colour.{u} → ZFSet.{u}) (cL : L → ZFSet.{u}) : (sys P).Name := graph cG (target cL) fun n => check P n

variable {cL : L → ZFSet.{u}} {cK : K → ZFSet.{u}} {cG : Colour.{u} → ZFSet.{u}}

theorem app_targetsN {p : P} {i t : (sys P).Name} :
    App p (targetsN cG cL) i t ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ n, i ≈[r] chk (cG n) ∧ t ≈[r] chk (target cL n) := by
  unfold targetsN
  rw [app_graph]
  refine forall₂_congr fun q _ => exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨n, s, rfl, h1, h2⟩
    exact ⟨_, h1, h2⟩
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, _, rfl, h1, h2⟩

theorem app_targetsN_chk (n : Colour.{u}) (p : P) : App p (targetsN cG cL) (chk (cG n)) (chk (target cL n)) :=
  app_targetsN.2 fun q _ => ⟨q, le_rfl, n, (sys P).atomic.eq_refl _ _, (sys P).atomic.eq_refl _ _⟩

/-- **The negative relation in the extension**: `L ↛ (L, (3)_ω)²`. -/
theorem not_arrow [LinearOrder L] [Infinite L] (hL : Injective cL) (hG : Injective cG) {p : P} (hsmall : Frc p (smallF _ L)) (hneg : Frc p (negF _ L)) :
    ¬ ArrF InjsF p (chk (img cL univ)) (natN 2) (chk (img cG univ)) (targetsN cG cL) := by
  classical
  intro h
  have hc : Injective fun t : Finset L => img cL (t : Set L) := (img_injective hL).comp Finset.coe_injective
  obtain ⟨p₁, hp₁, f, h1, h2⟩ := hneg p le_rfl
  have hF := colF_graph hL hG f 2 p₁
  obtain ⟨p₂, hp₂, i, hi, h3⟩ := h _ p₁ hp₁ hF p₁ le_rfl
  obtain ⟨p₃, hp₃, t, ht, h4⟩ := h3 p₂ le_rfl
  obtain ⟨p₄, hp₄, n, hn, htn⟩ := app_targetsN.1 ht p₃ le_rfl
  obtain ⟨p₅, hp₅, Y, hY, hinj, hhom⟩ := h4 p₄ hp₄
  have hn := (sys P).atomic.eq_mono hp₅ hn
  have htn := (sys P).atomic.eq_mono hp₅ htn
  have h51 : p₅ ≤ p₁ := hp₅.trans (hp₄.trans (hp₃.trans hp₂))
  -- pairs of elements of `Y` have the colour `n`
  have hpair : ∀ x y, x < y → ∀ q ≤ p₅, chk (cL x) ∈[q] Y → chk (cL y) ∈[q] Y → (f {x, y}).Val q n := by
    intro x y hxy q hq hx hy
    have h5 := hhom (chk (img cL (({x, y} : Finset L) : Set L))) q hq ⟨fun ν q₁ hq₁ hν => memF_of_dense fun q₂ hq₂ => ?_, ?_⟩
    · exact (app_graph_iff (cX := fun t : Finset L => img cL (t : Set L)) hc hG).1
        ((app_congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_mono hq hn)).1 h5)
    · obtain ⟨r, hr, z, hz, he⟩ := memF_img.1 hν q₂ hq₂
      refine ⟨r, hr, (memF_congr_left he).2 ?_⟩
      have hr' := hr.trans (hq₂.trans hq₁)
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact (sys P).atomic.mem_mono hr' hx
      · rw [Finset.mem_singleton.1 hz]
        exact (sys P).atomic.mem_mono hr' hy
    · have h6 := sizeF_img hL {x, y} q
      rwa [Finset.card_pair hxy.ne] at h6
  obtain ⟨p₆, hp₆, e, he⟩ := hinj p₅ le_rfl
  have h61 := hp₆.trans h51
  have he := he.congr ((sys P).atomic.eq_mono hp₆ htn) ((sys P).atomic.eq_refl _ _)
  cases n with
  | none =>
    have he : Inj p₆ e (chk (img cL univ)) Y := he
    let H : L → PName P Bit.{u} := fun x => ofPred (fun q => chk (cL x) ∈[q] Y) fun h h' => (sys P).atomic.mem_mono h h'
    have hH : ∀ x q, (H x).Val q tt ↔ chk (cL x) ∈[q] Y := fun x q => ⟨fun h => memF_of_dense (ofPred_val.1 h), fun h => ofPred_val_of (A := fun q => chk (cL x) ∈[q] Y) h⟩
    obtain ⟨p₇, hp₇, b, h5⟩ := h2 H p₆ h61 (fun x y q₁ hq₁ hxy q₂ hq₂ hx q₃ hq₃ hy =>
      hpair x y hxy q₃ (hq₃.trans (hq₂.trans (hq₁.trans hp₆))) ((hH x q₃).1 (hx.mono hq₃)) ((hH y q₃).1 hy)) p₆ le_rfl
    obtain ⟨p₈, hp₈, g, hg⟩ := h5 p₇ le_rfl
    have h86 : p₈ ≤ p₆ := hp₈.trans hp₇
    have hall : ∀ (x : L) (q : P), chk (cL x) ∈[q] chk (img cL univ) := fun x q => memF_chk_iff.2 (mem_img.2 ⟨x, mem_univ x, rfl⟩)
    obtain ⟨c, hc'⟩ := exists_family p₈ (Classical.arbitrary L) (fun (j : {x // x < b}) q x => ∃ y, (g j).Val q y ∧ App q e (chk (cL x)) (chk (cL y)))
      (fun j q _ r hr x ⟨y, h1, h2⟩ => ⟨y, h1.mono hr, app_mono hr h2⟩) (by
        rintro j q hq x x' ⟨y, h1, h2⟩ ⟨y', h1', h2'⟩
        obtain rfl := h1.unique h1'
        exact hL (chk_eq_of_eqF _ _ _ (he.one (hq.trans h86) (hall x q) (hall x' q) h2 h2')))
    obtain ⟨p₉, hp₉, x, hx⟩ := hsmall b c p₈ (h86.trans (h61.trans hp₁))
    obtain ⟨q₁, hq₁, z, hz, hez⟩ := he.total (hp₉.trans h86) (hall x p₉)
    have h15 : q₁ ≤ p₅ := hq₁.trans (hp₉.trans (h86.trans hp₆))
    obtain ⟨q₂, hq₂, y, -, hy⟩ := memF_img.1 (hY z q₁ h15 hz) q₁ le_rfl
    have h28 : q₂ ≤ p₈ := hq₂.trans (hq₁.trans hp₉)
    obtain ⟨q₃, hq₃, j, hj⟩ := hg y q₂ h28 ((hH y q₂).2 ((memF_congr_left hy).1 ((sys P).atomic.mem_mono hq₂ hz))) q₂ le_rfl
    exact hx j q₃ (hq₃.trans (hq₂.trans hq₁)) (val_of_forces (hc' j q₃ (hq₃.trans h28) x
      ⟨y, hj, (app_congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_mono hq₃ hy)).1 (app_mono (hq₃.trans hq₂) hez)⟩))
  | some m =>
    have he : Inj p₆ e (natN 3) Y := he
    obtain ⟨q₁, hq₁, x, hx, hxi⟩ := he.exists_values ((sys P).subset_mono hp₆ hY) p₆ le_rfl
    have hcard : ((Finset.range 3).image x).card = 3 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      exact fun i hi j hj h => hxi i (by simpa using hi) j (by simpa using hj) h
    have hY' : ∀ y ∈ (Finset.range 3).image x, chk (cL y) ∈[q₁] Y := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      have hi : i < 3 := by simpa using hi
      exact he.value hq₁ (natN_mem hi q₁) (hx i hi).2
    generalize (Finset.range 3).image x = s at hcard hY'
    have hs : ∀ k, chk (cL (s.orderEmbOfFin hcard k)) ∈[q₁] Y := fun k => hY' _ (s.orderEmbOfFin_mem hcard k)
    have hlt : ∀ {k l : Fin 3}, k < l → s.orderEmbOfFin hcard k < s.orderEmbOfFin hcard l := fun h => (s.orderEmbOfFin hcard).strictMono h
    have hv : ∀ k l : Fin 3, k < l → (f {s.orderEmbOfFin hcard k, s.orderEmbOfFin hcard l}).Val q₁ (some m) := fun k l hkl =>
      hpair _ _ (hlt hkl) q₁ (hq₁.trans hp₆) (hs k) (hs l)
    exact h1 (some m) q₁ (hq₁.trans h61) (show (some m : Colour.{u}) ≠ none by simp) _ _ _ q₁ le_rfl ⟨hlt (show (0 : Fin 3) < 1 by decide), hlt (show (1 : Fin 3) < 2 by decide)⟩ q₁ le_rfl
      ⟨hv 0 1 (by decide), hv 0 2 (by decide), hv 1 2 (by decide)⟩

/-- `L` has no largest element. -/
theorem exists_gt_of_small [LinearOrder L] [Infinite L] {p : P} (hsmall : Frc p (smallF _ L)) (x : L) : ∃ b, x < b := by
  by_contra! hcon
  obtain ⟨e⟩ : Nonempty (L ≃ {y // y < x}) := Cardinal.eq.1 <| by
    have h1 : (univ : Set L) = insert x (Iio x) := by
      ext y
      simpa [eq_comm, or_comm, le_iff_lt_or_eq] using hcon y
    have h2 : ℵ₀ ≤ #(Iio x) := by
      by_contra hlt
      have hfin : (Iio x).Finite := lt_aleph0_iff_set_finite.1 (not_le.1 hlt)
      exact Set.infinite_univ (α := L) (h1 ▸ hfin.insert x)
    rw [← mk_univ, h1, mk_insert (s := Iio x) (by simp), add_one_eq h2]
    rfl
  obtain ⟨r, -, y, hy⟩ := hsmall x (fun j => check P (e.symm j)) p le_rfl
  exact hy (e y) r le_rfl (check_val.2 (e.symm_apply_apply y))

/-- **The positive relation in the extension**: `P(L) → (|L| + 1, (4)_ω)³`. -/
theorem arrow_power [LinearOrder L] [WellFoundedLT L] [Infinite L] (hL : Injective cL) (hK : Injective cK) (hG : Injective cG) (hsub : ∀ y, cK y ⊆ img cL univ) {p : P}
    (hsmall : Frc p (smallF _ L)) (hpos : Frc p (posF _ K L)) :
    ArrF Injs1F p ((sys P).power (chk (img cL univ))) (natN 3) (chk (img cG univ)) (targetsN cG cL) := by
  classical
  intro F q hq hF q' hq'
  have hsubPw : ∀ (A : Set K) (r : P), (sys P).SubsetF r (chk (img cK A)) ((sys P).power (chk (img cL univ))) := by
    intro A r ν q₁ _ hν
    refine memF_of_dense fun q₂ hq₂ => ?_
    obtain ⟨r₁, hr₁, y, -, he⟩ := memF_img.1 hν q₂ hq₂
    exact ⟨r₁, hr₁, (memF_congr_left he).2 (((sys P).mem_power _ _ _).2 (subsetF_chk (hsub y) r₁))⟩
  have hGm : ∀ (n : Colour.{u}) (r : P), chk (cG n) ∈[r] chk (img cG univ) := fun n r => memF_chk_iff.2 (mem_img.2 ⟨n, mem_univ n, rfl⟩)
  -- the names of the colours of the finite subsets of `K`
  obtain ⟨c, hc⟩ := exists_family q (none : Colour.{u}) (fun (t : Finset K) r n => t.card = 3 ∧ App r F (chk (img cK (t : Set K))) (chk (cG n)))
    (fun t r _ r' hr' n ⟨h1, h2⟩ => ⟨h1, app_mono hr' h2⟩) (by
      rintro t r hr n n' ⟨h3, h1⟩ ⟨-, h1'⟩
      obtain ⟨r', hr', i, -, hi⟩ := hF (chk (img cK (t : Set K))) r hr ⟨hsubPw _ r, h3 ▸ sizeF_img hK t r⟩ r le_rfl
      exact hG (chk_eq_of_eqF _ _ _ ((sys P).atomic.eq_trans ((hi _).1 r' le_rfl (app_mono hr' h1)) ((sys P).atomic.eq_symm ((hi _).1 r' le_rfl (app_mono hr' h1'))))))
  have hcF : ∀ t : Finset K, t.card = 3 → ∀ r ≤ q, ∀ n, (c t).Val r n → App r F (chk (img cK (t : Set K))) (chk (cG n)) := by
    intro t h3 r hr n hv
    refine app_of_dense fun r₁ hr₁ => ?_
    obtain ⟨r₂, hr₂, i, hi, h⟩ := hF (chk (img cK (t : Set K))) r hr ⟨hsubPw _ r, h3 ▸ sizeF_img hK t r⟩ r₁ hr₁
    obtain ⟨r₃, hr₃, n', -, hn'⟩ := memF_img.1 hi r₂ le_rfl
    have h4 : App r₃ F (chk (img cK (t : Set K))) (chk (cG n')) := (h _).2 r₃ hr₃ ((sys P).atomic.eq_symm hn')
    have h5 := val_of_forces (hc t r₃ (hr₃.trans (hr₂.trans (hr₁.trans hr))) n' ⟨h3, h4⟩)
    obtain rfl := (hv.mono (hr₃.trans (hr₂.trans hr₁))).unique h5
    exact ⟨r₃, hr₃.trans hr₂, h4⟩
  -- homogeneous sets
  have hhom : ∀ r ≤ q, ∀ (Y : (sys P).Name) (n : Colour.{u}), (sys P).SubsetF r Y (chk (img cK univ)) →
      (∀ t : Finset K, t.card = 3 → ∀ r₁ ≤ r, (∀ x ∈ t, chk (cK x) ∈[r₁] Y) → (c t).Val r₁ n) → HomF r F Y (natN 3) (chk (cG n)) := by
    rintro r hr Y n hY h s r₁ hr₁ ⟨h1, h2⟩
    have : Nonempty K := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      obtain ⟨r₂, hr₂, f, hf, -⟩ := h2 r₁ le_rfl
      obtain ⟨r₃, hr₃, y, hy, -⟩ := hf.total le_rfl (natN_mem (show 0 < 3 by norm_num) r₂)
      obtain ⟨-, -, x, -⟩ := memF_img.1 (hY y r₃ (hr₃.trans (hr₂.trans hr₁)) (h1 y r₃ (hr₃.trans hr₂) hy)) r₃ le_rfl
      exact hne.elim x
    refine app_of_dense fun r₂ hr₂ => ?_
    obtain ⟨r₃, hr₃, t, ht, -, hst⟩ := h2.exists_finset (subsetF_trans h1 ((sys P).subset_mono hr₁ hY)) r₂ hr₂
    have h31 := hr₃.trans hr₂
    refine ⟨r₃, hr₃, (app_congr ((sys P).atomic.eq_refl _ _) hst ((sys P).atomic.eq_refl _ _)).2 (hcF t ht r₃ (h31.trans (hr₁.trans hr)) n (h t ht r₃ (h31.trans hr₁) fun x hx => ?_))⟩
    exact h1 _ r₃ h31 ((memF_congr_right hst).2 (memF_chk_iff.2 (mem_img.2 ⟨x, hx, rfl⟩)))
  obtain ⟨r, hr, hA | hB⟩ := hpos c q' (hq'.trans hq)
  · -- a set with four elements
    obtain ⟨r₁, hr₁, n, hn, h1⟩ := hA r le_rfl
    obtain ⟨r₂, hr₂, s, hs, h2⟩ := h1 r₁ le_rfl
    have hs : s.card = 4 := hs
    have h2q : r₂ ≤ q := hr₂.trans (hr₁.trans (hr.trans hq'))
    obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 (show n ≠ none from hn)
    refine ⟨r₂, hr₂.trans (hr₁.trans hr), chk (cG (some m)), hGm _ _, fun q₁ hq₁ => ⟨q₁, le_rfl, chk (target cL (some m)), app_targetsN_chk _ _, fun q₂ hq₂ =>
      ⟨q₂, le_rfl, chk (img cK (s : Set K)), hsubPw _ _, ?_, hhom q₂ (hq₂.trans (hq₁.trans h2q)) _ _ (subsetF_img (subset_univ _) _) fun t ht r₃ hr₃ hx => ?_⟩⟩⟩
    · intro q₃ _
      obtain ⟨y, hy⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      have h3 : (s.erase y).card = 3 := by rw [Finset.card_erase_of_mem hy, hs]
      obtain ⟨f, hf, -, hf'⟩ := exists_inj_finset hK (s.erase y) (A := (s : Set K)) (by simp) q₃
      rw [h3] at hf
      refine ⟨q₃, le_rfl, f, hf, fun q₄ _ => ⟨q₄, le_rfl, chk (cK y), memF_chk_iff.2 (mem_img.2 ⟨y, hy, rfl⟩), fun x q₅ _ _ r₅ _ h => ?_⟩⟩
      obtain ⟨_, _, z, hz, he⟩ := hf' r₅ x _ h r₅ le_rfl
      obtain rfl := hK (chk_eq_of_eqF _ _ _ he)
      exact absurd rfl (Finset.mem_erase.1 hz).1
    · exact h2 t r₃ (hr₃.trans (hq₂.trans hq₁)) ⟨fun x hx' => Finset.mem_coe.1 ((coe_mem_img hK).1 (memF_chk_iff.1 (hx x hx'))), ht⟩
  · -- a large homogeneous set in the colour `none`
    obtain ⟨r₁, hr₁, H, h1, h2⟩ := hB r le_rfl
    have h1q : r₁ ≤ q := hr₁.trans (hr.trans hq')
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : L, ∀ x, ¬ x < b₀ := ⟨wellFounded_lt.min univ ⟨Classical.arbitrary L, mem_univ _⟩, fun x => wellFounded_lt.not_lt_min univ (mem_univ x)⟩
    obtain ⟨r₂, hr₂, y₀, hy₀, -⟩ := h2 b₀ (fun j => absurd j.2 (hb₀ j.1)) r₁ le_rfl
    have hstep : ∀ (x : L) (g : {x' // x' < x} → PName P K), ∃ n : PName P K, ∀ q ≤ r₂, ∀ y, n.forces q y →
        (H y).Val q tt ∧ (∀ j, ∀ r' ≤ q, ¬ (g j).Val r' y) ∧ y ≠ y₀ := by
      intro x g
      obtain ⟨b, hb⟩ := exists_gt_of_small hsmall x
      refine exists_name (Φ := fun q y => (H y).Val q tt ∧ (∀ j, ∀ r' ≤ q, ¬ (g j).Val r' y) ∧ y ≠ y₀)
        (fun q _ r hr y ⟨h3, h4, h5⟩ => ⟨h3.mono hr, fun j r' hr' => h4 j r' (hr'.trans hr), h5⟩) fun q hq => ?_
      obtain ⟨r, hr, y, h3, h4⟩ := h2 b (fun j => if h : j.1 < x then g ⟨j.1, h⟩ else check P y₀) q (hq.trans hr₂)
      refine ⟨r, hr, y, h3, fun j r' hr' hv => h4 ⟨j.1, j.2.trans hb⟩ r' hr' ?_, ?_⟩
      · change PName.Val (if h : j.1 < x then g ⟨j.1, h⟩ else check P y₀) r' y
        rw [dite_eq_left j.2]
        exact hv
      · rintro rfl
        refine h4 ⟨x, hb⟩ r le_rfl ?_
        change PName.Val (if h : x < x then g ⟨x, h⟩ else check P y) r y
        rw [dite_eq_right (lt_irrefl x)]
        exact check_val.2 rfl
    choose st hst using hstep
    let inj : L → PName P K := wellFounded_lt.fix fun x g => st x fun j => g j.1 j.2
    have hfix : ∀ x, inj x = st x fun j => inj j.1 := fun x => WellFounded.fix_eq _ _ x
    have hin : ∀ x, ∀ q ≤ r₂, ∀ y, (inj x).forces q y → (H y).Val q tt ∧ (∀ x' < x, ∀ r' ≤ q, ¬ (inj x').Val r' y) ∧ y ≠ y₀ := by
      intro x q hq y h
      rw [hfix] at h
      obtain ⟨h3, h4, h5⟩ := hst _ _ q hq y h
      exact ⟨h3, fun x' hx' => h4 ⟨x', hx'⟩, h5⟩
    let Y : (sys P).Name := coll (fun y : ULift.{u + 1} K => chk (cK y.down)) fun y r => (H y.down).Val r tt
    have hYm : ∀ (ν : (sys P).Name) (q : P), ν ∈[q] Y ↔ ∀ q' ≤ q, ∃ r ≤ q', ∃ y, (H y).Val r tt ∧ ν ≈[r] chk (cK y) := by
      intro ν q
      refine (mem_coll_of_down (fun y : ULift.{u + 1} K => chk (cK y.down)) (fun y r => (H y.down).Val r tt) (fun y _ _ h hq => PName.Val.mono h hq) ν q).trans ?_
      exact forall₂_congr fun q _ => exists_congr fun r => and_congr_right fun _ => ⟨fun ⟨y, h⟩ => ⟨y.down, h⟩, fun ⟨y, h⟩ => ⟨⟨y⟩, h⟩⟩
    have hYK : ∀ (y : K) (q : P), chk (cK y) ∈[q] Y ↔ (H y).Val q tt := by
      intro y q
      rw [hYm]
      constructor
      · intro h
        refine PName.val_of_dense_val fun q' hq' => ?_
        obtain ⟨r, hr, y', h3, h4⟩ := h q' hq'
        obtain rfl := hK (chk_eq_of_eqF _ _ _ h4)
        exact ⟨r, hr, h3⟩
      · exact fun h q' hq' => ⟨q', le_rfl, y, h.mono hq', (sys P).atomic.eq_refl _ _⟩
    have hYs : ∀ q : P, (sys P).SubsetF q Y (chk (img cK univ)) := fun q ν q₁ _ hν => memF_img.2 fun q₂ hq₂ => by
      obtain ⟨r, hr, y, -, he⟩ := (hYm ν q₁).1 hν q₂ hq₂
      exact ⟨r, hr, y, mem_univ y, he⟩
    refine ⟨r₂, hr₂.trans (hr₁.trans hr), chk (cG none), hGm _ _, fun q₁ hq₁ => ⟨q₁, le_rfl, chk (target cL none), app_targetsN_chk _ _, fun q₂ hq₂ =>
      ⟨q₂, le_rfl, Y, subsetF_trans (hYs _) (hsubPw univ _), ?_, hhom q₂ (hq₂.trans (hq₁.trans (hr₂.trans h1q))) _ _ (hYs _) fun t ht r₃ hr₃ hx => ?_⟩⟩⟩
    · intro q₃ hq₃
      have h3 : q₃ ≤ r₂ := hq₃.trans (hq₂.trans hq₁)
      refine ⟨q₃, le_rfl, graph cL cK inj, inj_graph hL hK (fun x r hr y h => (hYK y r).2 (hin x r (hr.trans h3) y h).1) (fun x x' r hr y h h' => ?_), fun q₄ hq₄ =>
        ⟨q₄, le_rfl, chk (cK y₀), (hYK y₀ q₄).2 (hy₀.mono (hq₄.trans h3)), fun x q₅ hq₅ _ r₅ hr₅ h => ?_⟩⟩
      · rcases lt_trichotomy x x' with hlt | heq | hlt
        · exact absurd (val_of_forces h) ((hin x' r (hr.trans h3) y h').2.1 x hlt r le_rfl)
        · exact heq
        · exact absurd (val_of_forces h') ((hin x r (hr.trans h3) y h).2.1 x' hlt r le_rfl)
      · obtain ⟨r₆, hr₆, x', y, h4, -, h5⟩ := app_graph.1 h r₅ le_rfl
        exact (hin x' r₆ (hr₆.trans (hr₅.trans (hq₅.trans (hq₄.trans h3)))) y h4).2.2 (hK (chk_eq_of_eqF _ _ _ h5)).symm
    · exact h1 t r₃ (hr₃.trans (hq₂.trans (hq₁.trans hr₂))) ht r₃ le_rfl fun x r₄ hr₄ hx' => (hYK x r₄).1 ((sys P).atomic.mem_mono hr₄ (hx x hx'))

/-! ## The remaining hypotheses -/

theorem injsF_omega [Infinite L] (hL : Injective cL) (p : P) : InjsF p omegaN (chk (img cL univ)) := by
  classical
  intro q _
  let e := Infinite.natEmbedding L
  let g : ZFSet.{u} → ZFSet.{u} := fun z => if h : ∃ i : ℕ, ((i : ℕ) : Ordinal.{u}).toZFSet = z then cL (e h.choose) else ∅
  have hg : ∀ i : ℕ, g ((i : ℕ) : Ordinal.{u}).toZFSet = cL (e i) := by
    intro i
    have h : ∃ j : ℕ, ((j : ℕ) : Ordinal.{u}).toZFSet = ((i : ℕ) : Ordinal.{u}).toZFSet := ⟨i, rfl⟩
    have h2 : h.choose = i := by exact_mod_cast Ordinal.toZFSet_injective h.choose_spec
    simp only [g, dite_eq_left h, h2]
  have hN : ∀ z ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet, ∃ i : ℕ, ((i : ℕ) : Ordinal.{u}).toZFSet = z := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨k, rfl⟩
  refine ⟨q, le_rfl, gGraph _ g, forces_injection_gGraph ?_ ?_ q⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := hN a ha
    rw [hg]
    exact mem_img.2 ⟨_, mem_univ _, rfl⟩
  · intro a ha a' ha' h
    obtain ⟨i, rfl⟩ := hN a ha
    obtain ⟨i', rfl⟩ := hN a' ha'
    rw [hg, hg] at h
    rw [e.injective (hL h)]

theorem injsF_target [Infinite L] (hL : Injective cL) {p : P} {i t : (sys P).Name} (h : App p (targetsN cG cL) i t) : InjsF p (natN 3) t := by
  intro q hq
  obtain ⟨r, hr, n, -, ht⟩ := app_targetsN.1 h q hq
  have key : ∃ f : (sys P).Name, Inj r f (natN 3) (chk (target cL n)) := by
    cases n with
    | none =>
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq L 3
      obtain ⟨f, hf, -⟩ := exists_inj_finset hL s (subset_univ _) r
      exact ⟨f, hs ▸ hf⟩
    | some m => exact ⟨_, forces_injection_gGraph (g := id) (fun _ h => h) (fun _ _ _ _ h => h) r⟩
  obtain ⟨f, hf⟩ := key
  exact ⟨r, hr, f, hf.congr ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_symm ht)⟩

/-- Two different sets of the ground model remain different. -/
theorem twoF_of {p : P} {a x y : ZFSet.{u}} (hx : x ∈ a) (hy : y ∈ a) (h : x ≠ y) : TwoF p (chk a) :=
  fun q _ => ⟨q, le_rfl, chk x, memF_chk_iff.2 hx, fun q' _ => ⟨q', le_rfl, chk y, memF_chk_iff.2 hy, fun q'' _ he => h (chk_eq_of_eqF _ _ q'' he)⟩⟩

/-- An injective map of a type into the sets. -/
theorem exists_code (X : Type u) : ∃ c : X → ZFSet.{u}, Injective c :=
  ⟨fun x => (Ordinal.typein (WellOrderingRel (α := X)) x).toZFSet, Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _)⟩

/-- **The negation of problem 1167 is forced.** Let `L` be a well-order and `#K ≤ 2 ^ #L`. If every condition of `P` forces `PhiW K L`, then every condition forces the first-order sentence `Q.neg` in the full
forcing extension of the universe by `P`. -/
theorem forces_not_Q [LinearOrder L] [WellFoundedLT L] (hKL : #K ≤ 2 ^ #L) (h : (PhiW K L).Forced P) (p : P) : (sys P).Forces Fin.elim0 p Q.neg := by
  classical
  have : Infinite L := Infinite.of_not_fintype fun hf => by
    obtain ⟨_, _, x, hx⟩ := (h p).1 Finset.univ p le_rfl
    exact hx (Finset.mem_univ x)
  obtain ⟨cL, hL⟩ := exists_code L
  obtain ⟨cG, hG⟩ := exists_code Colour.{u}
  rw [← mk_set] at hKL
  obtain ⟨e⟩ := hKL
  have hK : Injective fun y => img cL (e y) := (img_injective hL).comp e.injective
  have hsub : ∀ y, img cL (e y) ⊆ img cL univ := fun y z hz => by
    obtain ⟨x, -, hx⟩ := mem_img.1 hz
    exact mem_img.2 ⟨x, mem_univ x, hx⟩
  obtain ⟨-, -, hsmall, hneg, hpos, -⟩ := h p
  have h01 : ((0 : ℕ) : Ordinal.{u}).toZFSet ≠ ((1 : ℕ) : Ordinal.{u}).toZFSet := fun h => by simpa using Ordinal.toZFSet_injective h
  refine forces_neg_Q (r := natN 2) (r' := natN 3) (L := chk (img cL univ)) (Γ := chk (img cG univ)) (T := targetsN cG cL) (Pw := (sys P).power (chk (img cL univ)))
    (natN_memF_omegaN 2 p) (twoF_of (Ordinal.mem_toZFSet_iff.2 ⟨_, by norm_num, rfl⟩) (Ordinal.mem_toZFSet_iff.2 ⟨_, by norm_num, rfl⟩) h01) ?_ (injsF_omega hL p)
    (twoF_of (mem_img.2 ⟨none, mem_univ _, rfl⟩) (mem_img.2 ⟨some ⟨0⟩, mem_univ _, rfl⟩) fun h => by simpa using hG h) (funF_graph hG _ p)
    (fun i t q _ h => injsF_target hL h) (fun x => ⟨fun q _ h => ((sys P).mem_power _ _ _).1 h, fun q _ h => ((sys P).mem_power _ _ _).2 h⟩)
    (arrow_power hL hK hG hsub hsmall hpos) fun q hq => not_arrow hL hG (forced.mono hsmall hq) (forced.mono hneg hq)
  rw [natN_succ 2]
  exact succF_ordN _ p

end
end Erdos1167.FO
