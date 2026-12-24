import Erdos1167.Partition

/-!
# The negative relation for pairs (Theorem 1 (a) of Part I of the supplement)

Let `τ` be a singular cardinal with `2 ^ τ = τ⁺`, and let `lam` be an infinite cardinal with `cf lam = τ⁺`. Then
`lam ↛ (lam, (3)_{cf τ})²` (`not_arrow_pairs`). The colouring comes from a colouring of the pairs of `τ⁺`
(`exists_pair_coloring`, Erdős–Hajnal–Rado). For `cf τ = ω` this is a statement about the relation of Formal Conjectures
(`not_pairs`, `not_statement`).
-/

open Cardinal Set Ordinal
universe u
namespace Erdos1167

/-! ### Preliminaries -/

/-- Recursion along a well-order: `f w` is a given function of the values `f i`, `i < w`. -/
private theorem exists_rec {W : Type u} {β : Type*} [LinearOrder W] [WellFoundedLT W]
    (G : ∀ w : W, (Iio w → β) → β) : ∃ f : W → β, ∀ w, f w = G w (fun i => f i.1) := by
  have hwf : WellFounded ((· < ·) : W → W → Prop) := wellFounded_lt
  refine ⟨hwf.fix (fun w ih => G w (fun i => ih i.1 i.2)), fun w => ?_⟩
  rw [hwf.fix_eq]

/-- A singular cardinal is a limit cardinal. -/
private theorem succ_lt_of_singular {τ ν : Cardinal.{u}} (hcof : τ.ord.cof < τ) (hν : ℵ₀ ≤ ν) (h : ν < τ) :
    Order.succ ν < τ := by
  refine lt_of_le_of_ne (Order.succ_le_of_lt h) fun he => ?_
  have := (isRegular_succ hν).cof_ord
  rw [he] at this
  exact hcof.ne this

/-- `Iic x` is as small as `Iio x`. -/
private theorem mk_Iic_le_of {X : Type u} [LinearOrder X] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {x : X} (h : #(Iio x) ≤ κ) :
    #(Iic x) ≤ κ := by
  rw [← Iio_insert]
  exact mk_insert_le.trans (add_le_of_le hκ h (one_le_aleph0.trans hκ))

/-- A union of at most `κ` sets of size at most `κ`. -/
private theorem mk_iUnion_le_of_forall {ι α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hι : #ι ≤ κ) {A : ι → Set α}
    (hA : ∀ i, #(A i) ≤ κ) : #(⋃ i, A i) ≤ κ := by
  refine mk_iUnion_le_sum_mk.trans ((sum_le_sum _ (fun _ => κ) hA).trans ?_)
  rw [sum_const']
  exact (mul_le_mul_left hι κ).trans (mul_eq_self hκ).le

/-- A type of singular size `τ` splits into `cf τ` pieces of size `< τ`; the bounds `s j` do not depend on the type. -/
private theorem exists_split {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hcof : τ.ord.cof < τ) {J : Type u} (hJ : #J = τ.ord.cof) :
    ∃ s : J → Cardinal.{u}, (∀ j, ℵ₀ ≤ s j ∧ s j < τ) ∧
      ∀ {X : Type u} (T : Set X), #T ≤ τ → ∃ K : J → Set X, (∀ j, #(K j) ≤ s j) ∧ T ⊆ ⋃ j, K j := by
  have hτ0 : ℵ₀ < τ := by
    refine lt_of_le_of_lt ?_ hcof
    rw [aleph0_le_cof_iff, one_lt_cof_iff]
    exact isSuccLimit_ord hτ
  obtain ⟨C, hC, hCc⟩ := Order.exists_cof_eq τ.ord.ToType
  rw [cof_toType, ← hJ] at hCc
  obtain ⟨c⟩ := Cardinal.eq.1 hCc.symm
  have hIic : ∀ x : τ.ord.ToType, #(Iic x) < τ := fun x =>
    (mk_Iic_le_of (le_max_left _ _) (le_max_right ℵ₀ _)).trans_lt
      (max_lt hτ0 (by simpa using mk_Iio_lt x (by simp)))
  refine ⟨fun j => max ℵ₀ #(Iic (c j).1), fun j => ⟨le_max_left _ _, max_lt hτ0 (hIic _)⟩, fun {X} T hT => ?_⟩
  rw [← mk_ord_toType τ] at hT
  obtain ⟨g⟩ := hT
  refine ⟨fun j => (fun x : T => x.1) '' {x : T | g x ≤ (c j).1}, fun j => ?_, fun x hx => ?_⟩
  · refine mk_image_le.trans (le_trans ?_ (le_max_right _ _))
    exact mk_le_of_injective (f := fun x : {x : T | g x ≤ (c j).1} => (⟨g x.1, x.2⟩ : Iic (c j).1))
      fun x y h => Subtype.ext (g.injective (congrArg Subtype.val h))
  · obtain ⟨y, hy, hxy⟩ := hC (g ⟨x, hx⟩)
    refine mem_iUnion.2 ⟨c.symm ⟨y, hy⟩, ⟨x, hx⟩, ?_, rfl⟩
    simpa using hxy

/-- A partial choice of points `x ∈ S i ∖ U` that is free for `f`, and maximal: `P` is the graph. -/
private theorem exists_maximal_choice {X I : Type u} (f : X → Set X) (hf : ∀ x, x ∉ f x) (S : I → Set X) (U : Set X) :
    ∃ P : Set (I × X), (∀ p ∈ P, p.2 ∈ S p.1 ∧ p.2 ∉ U) ∧ (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) ∧
      (∀ p ∈ P, ∀ q ∈ P, p.2 ∉ f q.2) ∧
      ∀ i, (∀ p ∈ P, p.1 ≠ i) → ∀ x ∈ S i, x ∉ U → (∀ p ∈ P, x ∉ f p.2) → ∃ p ∈ P, p.2 ∈ f x := by
  let Q : Set (Set (I × X)) := {P | (∀ p ∈ P, p.2 ∈ S p.1 ∧ p.2 ∉ U) ∧ (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) ∧
      (∀ p ∈ P, ∀ q ∈ P, p.2 ∉ f q.2)}
  obtain ⟨P, hP⟩ : ∃ P, Maximal (· ∈ Q) P := by
    refine zorn_subset Q fun c hc hch => ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro p ⟨s, hs, hp⟩; exact (hc hs).1 p hp
    · rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩
      rcases hch.total hs ht with h | h
      · exact (hc ht).2.1 p (h hp) q hq
      · exact (hc hs).2.1 p hp q (h hq)
    · rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩
      rcases hch.total hs ht with h | h
      · exact (hc ht).2.2 p (h hp) q hq
      · exact (hc hs).2.2 p hp q (h hq)
  obtain ⟨h1, h2, h3⟩ := hP.prop
  refine ⟨P, h1, h2, h3, fun i hi x hx hxU hxf => ?_⟩
  by_contra! hcon
  have hins : insert (i, x) P ∈ Q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p (rfl | hp); exacts [⟨hx, hxU⟩, h1 p hp]
    · rintro p (rfl | hp) q (rfl | hq) h
      · rfl
      · exact absurd h.symm (hi q hq)
      · exact absurd h (hi p hp)
      · exact h2 p hp q hq h
    · rintro p (rfl | hp) q (rfl | hq)
      · exact hf x
      · exact hxf q hq
      · exact hcon p hp
      · exact h3 p hp q hq
  exact hi _ (hP.le_of_ge hins (subset_insert _ _) (mem_insert _ _)) rfl

/-- A set mapping with small values has a small free set that meets `≤ ν` given sets of size `> ν⁺`. -/
private theorem exists_free {X I : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (f : X → Set X) (hf : ∀ x, x ∉ f x)
    (hfν : ∀ x, #(f x) ≤ ν) (hI : #I ≤ ν) (S : I → Set X) (hS : ∀ i, Order.succ ν < #(S i)) :
    ∃ Y : Set X, #Y ≤ ν ∧ (∀ a ∈ Y, ∀ b ∈ Y, a ∉ f b) ∧ (∀ a ∈ Y, ∃ i, a ∈ S i) ∧ ∀ i, (Y ∩ S i).Nonempty := by
  have hreg := isRegular_succ hν
  -- the sets `P w`, one after the other
  choose G hG1 hG2 hG3 hG4 using exists_maximal_choice f hf S
  obtain ⟨P, hP⟩ := exists_rec (W := (Order.succ ν).ord.ToType) (β := Set (I × X))
    fun w g => G (⋃ i : Iio w, Prod.snd '' g i)
  have hPc : ∀ w, #(P w) ≤ ν := fun w => by
    refine le_trans (mk_le_of_injective (f := fun p : P w => p.1.1) fun p q h => ?_) hI
    have h2 := hG2 (⋃ i : Iio w, Prod.snd '' P i)
    rw [← hP w] at h2
    exact Subtype.ext (h2 _ p.2 _ q.2 h)
  -- a total choice finishes the proof
  by_cases hD : ∃ w, ∀ i, ∃ p ∈ P w, p.1 = i
  · obtain ⟨w, hw⟩ := hD
    have h1 := hG1 (⋃ i : Iio w, Prod.snd '' P i)
    have h3 := hG3 (⋃ i : Iio w, Prod.snd '' P i)
    rw [← hP w] at h1 h3
    refine ⟨Prod.snd '' P w, mk_image_le.trans (hPc w), ?_, ?_, fun i => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact h3 p hp q hq
    · rintro _ ⟨p, hp, rfl⟩; exact ⟨p.1, (h1 p hp).1⟩
    · obtain ⟨p, hp, rfl⟩ := hw i
      exact ⟨p.2, ⟨p, hp, rfl⟩, (h1 p hp).1⟩
  exfalso
  push Not at hD
  choose i hi using hD
  -- the same index is missing `ν⁺` times
  obtain ⟨i₀, hi₀⟩ := infinite_pigeonhole_card i (Order.succ ν) (by simp) (hν.trans (Order.le_succ _))
    (by rw [hreg.cof_ord]; exact hI.trans_lt (Order.lt_succ _))
  -- a point of `S i₀` outside everything
  let B : Set X := ⋃ w, ⋃ p : P w, insert p.1.2 (f p.1.2)
  have hνs : ν ≤ Order.succ ν := Order.le_succ ν
  have hB : #B ≤ Order.succ ν :=
    mk_iUnion_le_of_forall (hν.trans hνs) (by simp) fun w => (mk_iUnion_le_of_forall hν (hPc w) fun p =>
      mk_insert_le.trans (add_le_of_le hν (hfν _) (one_le_aleph0.trans hν))).trans hνs
  obtain ⟨x, hx, hxB⟩ : ∃ x ∈ S i₀, x ∉ B := by
    by_contra! hcon
    exact absurd ((mk_le_mk_of_subset hcon).trans hB) (not_le.2 (hS i₀))
  have hxB' : ∀ w, ∀ p ∈ P w, x ≠ p.2 ∧ x ∉ f p.2 := fun w p hp => by
    constructor
    · rintro rfl; exact hxB (mem_iUnion₂.2 ⟨w, ⟨p, hp⟩, mem_insert _ _⟩)
    · exact fun h => hxB (mem_iUnion₂.2 ⟨w, ⟨p, hp⟩, mem_insert_of_mem _ h⟩)
  have key : ∀ w : i ⁻¹' {i₀}, ∃ p ∈ P w.1, p.2 ∈ f x := fun ⟨w, hw⟩ => by
    have h4 := hG4 (⋃ i : Iio w, Prod.snd '' P i) i₀
    rw [← hP w] at h4
    refine h4 (fun p hp h => hi w p hp (h.trans hw.symm)) x hx ?_ fun p hp => (hxB' w p hp).2
    intro h
    obtain ⟨v, p, hp, h⟩ := mem_iUnion.1 h
    exact (hxB' _ p hp).1 h.symm
  choose p hp hpx using key
  have hinj : Function.Injective fun w : i ⁻¹' {i₀} => (⟨(p w).2, hpx w⟩ : f x) := by
    have hlt : ∀ v w : i ⁻¹' {i₀}, v.1 < w.1 → (p v).2 ≠ (p w).2 := fun v w hvw h => by
      have h1 := hG1 (⋃ i : Iio w.1, Prod.snd '' P i)
      rw [← hP w.1] at h1
      exact (h1 _ (hp w)).2 (mem_iUnion.2 ⟨⟨v.1, hvw⟩, p v, hp v, h⟩)
    intro v w h
    have h : (p v).2 = (p w).2 := congrArg Subtype.val h
    rcases lt_trichotomy v.1 w.1 with h1 | h1 | h1
    · exact absurd h (hlt v w h1)
    · exact Subtype.ext h1
    · exact absurd h.symm (hlt w v h1)
  exact absurd ((hi₀.trans (mk_le_of_injective hinj)).trans (hfν x)) (not_le.2 (Order.lt_succ ν))

/-- One colour: the sets `F β` of the points `α < β` such that `{α, β}` may get this colour, by recursion on `β`. -/
private theorem exists_layer {X : Type u} [LinearOrder X] [WellFoundedLT X] {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (S : X → Set X) (hS : ∀ ξ, Order.succ ν < #(S ξ)) (K : X → Set X) (hK : ∀ β, #(K β) ≤ ν)
    (hKS : ∀ β, ∀ ξ ∈ K β, S ξ ⊆ Iio β) :
    ∃ F : X → Set X, ∀ β, F β ⊆ Iio β ∧ (∀ a ∈ F β, ∀ b ∈ F β, a ∉ F b) ∧ ∀ ξ ∈ K β, (F β ∩ S ξ).Nonempty := by
  classical
  let Good (F : X → Set X) (β : X) (Y : Set X) : Prop :=
    #Y ≤ ν ∧ (∀ a ∈ Y, ∀ b ∈ Y, a ∉ F b) ∧ Y ⊆ Iio β ∧ ∀ ξ ∈ K β, (Y ∩ S ξ).Nonempty
  let ext (β : X) (g : Iio β → Set X) : X → Set X := fun x => if h : x < β then g ⟨x, h⟩ else ∅
  obtain ⟨F, hF⟩ := exists_rec (W := X) (β := Set X)
    fun β g => if h : ∃ Y, Good (ext β g) β Y then h.choose else ∅
  have key : ∀ β, Good (ext β fun i => F i) β (F β) := fun β => by
    induction β using WellFoundedLT.induction with | ind β ih => ?_
    have hf : ∀ x, x ∉ ext β (fun i => F i) x ∧ #(ext β (fun i => F i) x) ≤ ν := fun x => by
      by_cases h : x < β
      · simp only [ext, dite_eq_left h]
        exact ⟨fun hx => lt_irrefl x ((ih x h).2.2.1 hx), (ih x h).1⟩
      · simp [ext, h]
    have hex : ∃ Y, Good (ext β fun i => F i) β Y := by
      obtain ⟨Y, h1, h2, h3, h4⟩ := exists_free hν _ (fun x => (hf x).1) (fun x => (hf x).2) (hK β)
        (fun ξ => S ξ) fun ξ => hS ξ
      refine ⟨Y, h1, h2, fun a ha => ?_, fun ξ hξ => h4 ⟨ξ, hξ⟩⟩
      obtain ⟨ξ, hξ⟩ := h3 a ha
      exact hKS β _ ξ.2 hξ
    rw [hF β, dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨F, fun β => ⟨(key β).2.2.1, fun a ha b hb => ?_, (key β).2.2.2⟩⟩
  have hbβ : b < β := (key β).2.2.1 hb
  simpa only [ext, dite_eq_left hbβ] using (key β).2.1 a ha b hb

/-- An enumeration of the subsets of size `τ` of a set of size `τ⁺ = 2 ^ τ`. -/
private theorem exists_enum {X : Type u} {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (h2 : 2 ^ τ = Order.succ τ)
    (hX : #X = Order.succ τ) : ∃ S : X → Set X, (∀ ξ, #(S ξ) = τ) ∧ ∀ A : Set X, #A = τ → ∃ ξ, S ξ = A := by
  have hle : #{A : Set X // #A = τ} ≤ #X := by
    refine (mk_le_of_injective (β := {A : Set X // #A ≤ τ}) (f := fun A => ⟨A.1, A.2.le⟩)
      fun A B h => Subtype.ext (by simpa using h)).trans ((mk_bounded_set_le X τ).trans (le_of_eq ?_))
    rw [hX, max_eq_left (hτ.trans (Order.le_succ τ)), ← h2, ← power_mul, mul_eq_self hτ]
  obtain ⟨A₀, hA₀⟩ : ∃ A : Set X, #A = τ := le_mk_iff_exists_set.1 (by rw [hX]; exact Order.le_succ τ)
  have : Nonempty {A : Set X // #A = τ} := ⟨⟨A₀, hA₀⟩⟩
  obtain ⟨g⟩ := hle
  exact ⟨fun ξ => (Function.invFun g ξ).1, fun ξ => (Function.invFun g ξ).2, fun A hA =>
    ⟨g ⟨A, hA⟩, congrArg Subtype.val (Function.leftInverse_invFun g.injective ⟨A, hA⟩)⟩⟩

/-! ### The colouring of the pairs of `τ⁺` -/

/-- Erdős–Hajnal–Rado: a colouring of the pairs of `τ⁺` for singular `τ` with `2 ^ τ = τ⁺`. `none` is the colour `0`. -/
theorem exists_pair_coloring {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hcof : τ.ord.cof < τ) (h2 : 2 ^ τ = Order.succ τ)
    {X : Type u} [LinearOrder X] [WellFoundedLT X] (hX : #X = Order.succ τ) (hXi : ∀ x : X, #(Iio x) < #X)
    {J : Type u} (hJ : #J = τ.ord.cof) :
    ∃ e : X → X → Option J,
      (∀ a b c : X, a < b → b < c → ∀ j, ¬ (e a b = some j ∧ e a c = some j ∧ e b c = some j)) ∧
      (∀ A : Set X, #A = τ → ∃ t, ∀ b, t < b → ∃ a ∈ A, a < b ∧ e a b ≠ none) := by
  classical
  have hIic : ∀ x : X, #(Iic x) ≤ τ := fun x => mk_Iic_le_of hτ (Order.lt_succ_iff.1 (hX ▸ hXi x))
  obtain ⟨s, hs, hsplit⟩ := exists_split hτ hcof hJ
  obtain ⟨S, hS, hSA⟩ := exists_enum hτ h2 hX
  choose K hK1 hK2 using fun β : X =>
    hsplit {ξ | ξ < β ∧ S ξ ⊆ Iio β} ((mk_le_mk_of_subset fun ξ hξ => hξ.1.le).trans (hIic β))
  choose F hF using fun j => exists_layer (hs j).1 S
    (fun ξ => by rw [hS]; exact succ_lt_of_singular hcof (hs j).1 (hs j).2) (fun β => K β j ∩ {ξ | S ξ ⊆ Iio β})
    (fun β => (mk_le_mk_of_subset inter_subset_left).trans (hK1 β j)) (fun β ξ hξ => hξ.2)
  let e : X → X → Option J := fun a b => if h : ∃ j, a ∈ F j b then some h.choose else none
  have he : ∀ {a b j}, e a b = some j → a ∈ F j b := fun {a b j} h => by
    by_cases h1 : ∃ j, a ∈ F j b
    · simp only [e, dite_eq_left h1, Option.some.injEq] at h
      exact h ▸ h1.choose_spec
    · simp [e, h1] at h
  refine ⟨e, fun a b c _ _ j ⟨h1, h2, h3⟩ => (hF j c).2.1 a (he h2) b (he h3) (he h1), fun A hA => ?_⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t, ∀ a ∈ A, a < t := by
    by_contra! hcon
    have h1 : (univ : Set X) ⊆ ⋃ a : A, Iic a.1 := fun x _ => by
      obtain ⟨a, ha, hxa⟩ := hcon x
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩
    have h2 := (mk_le_mk_of_subset h1).trans (mk_iUnion_le_of_forall hτ hA.le fun a => hIic a.1)
    rw [mk_univ, hX] at h2
    exact absurd h2 (not_le.2 (Order.lt_succ τ))
  obtain ⟨ξ, rfl⟩ := hSA A hA
  refine ⟨max t₀ ξ, fun b hb => ?_⟩
  have hSb : S ξ ⊆ Iio b := fun a ha => (ht₀ a ha).trans ((le_max_left _ _).trans_lt hb)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hK2 b ⟨(le_max_right _ _).trans_lt hb, hSb⟩)
  obtain ⟨a, haF, haS⟩ := (hF j b).2.2 ξ ⟨hj, hSb⟩
  refine ⟨a, haS, hSb haS, ?_⟩
  have h1 : ∃ j, a ∈ F j b := ⟨j, haF⟩
  simp [e, h1]

/-! ### From `τ⁺` to `lam` -/

/-- A partition of `lam` into `cf lam` blocks such that fewer than `cf lam` blocks have size `< lam` together. -/
private theorem exists_blocks {lam : Cardinal.{u}} {X : Type u} (hX : #X = lam.ord.cof) :
    ∃ B : lam.ord.ToType → X, ∀ T : Set X, #T < #X → #{x | B x ∈ T} < lam := by
  obtain ⟨C, hC, hCc⟩ := Order.exists_cof_eq lam.ord.ToType
  rw [cof_toType, ← hX] at hCc
  obtain ⟨c⟩ := Cardinal.eq.1 hCc.symm
  have hB : ∀ x : lam.ord.ToType, ∃ i, x ≤ (c i).1 := fun x => by
    obtain ⟨y, hy, hxy⟩ := hC x
    exact ⟨c.symm ⟨y, hy⟩, by simpa using hxy⟩
  choose B hB using hB
  refine ⟨B, fun T hT => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i ∈ T, (c i).1 < d := by
    by_contra! hcon
    have h1 : IsCofinal ((fun i => (c i).1) '' T) := fun x => by
      obtain ⟨i, hi, hx⟩ := hcon x
      exact ⟨_, ⟨i, hi, rfl⟩, hx⟩
    have h2 := (Order.cof_le h1).trans mk_image_le
    rw [cof_toType, ← hX] at h2
    exact absurd h2 (not_le.2 hT)
  refine (mk_le_mk_of_subset fun x hx => ?_).trans_lt (by simpa using mk_Iio_lt d (by simp))
  exact (hB x).trans_lt (hd _ hx)

/-- The colouring of the pairs of `Λ` that `e` induces through `B`. -/
private theorem exists_lift {L X J : Type u} [LinearOrder X] (B : L → X) (e : X → X → Option J) :
    ∃ f : Finset L → Option J, ∀ [DecidableEq L] (x y : L), (B x < B y → f {x, y} = e (B x) (B y)) ∧
      (B x = B y → f {x, y} = none) := by
  classical
  let f : Finset L → Option J := fun s =>
    if h : ∃ p : L × L, s = {p.1, p.2} ∧ B p.1 < B p.2 then e (B h.choose.1) (B h.choose.2) else none
  have hp : ∀ {x y : L} {p : L × L}, ({x, y} : Finset L) = {p.1, p.2} → B p.1 < B p.2 →
      (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) := fun {x y p} h hB => by
    have h1 : p.1 = x ∨ p.1 = y := by
      have : p.1 ∈ ({x, y} : Finset L) := by rw [h]; simp
      simpa using this
    have h2 : p.2 = x ∨ p.2 = y := by
      have : p.2 ∈ ({x, y} : Finset L) := by rw [h]; simp
      simpa using this
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at hB; exact absurd hB (lt_irrefl _)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · rw [h1, h2] at hB; exact absurd hB (lt_irrefl _)
  refine ⟨f, fun {inst} x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain rfl : inst = Classical.decEq L := Subsingleton.elim _ _
    have hex : ∃ p : L × L, ({x, y} : Finset L) = {p.1, p.2} ∧ B p.1 < B p.2 := ⟨(x, y), rfl, h⟩
    simp only [f, dite_eq_left hex]
    rcases hp hex.choose_spec.1 hex.choose_spec.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · have := hex.choose_spec.2
      rw [h1, h2] at this
      exact absurd this h.asymm
  · obtain rfl : inst = Classical.decEq L := Subsingleton.elim _ _
    have hex : ¬ ∃ p : L × L, ({x, y} : Finset L) = {p.1, p.2} ∧ B p.1 < B p.2 := by
      rintro ⟨p, h1, h2⟩
      rcases hp h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4, h] at h2; exact lt_irrefl _ h2
      · rw [h3, h4, h] at h2; exact lt_irrefl _ h2
    simp only [f, dite_eq_right hex]

set_option linter.unusedVariables false in -- `hlam` follows from `hcl`
/-- The negative relation for pairs, with an arbitrary set of `cf τ` colours. -/
theorem not_arrow_pairs {lam τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hcof : τ.ord.cof < τ) (h2 : 2 ^ τ = Order.succ τ)
    (hlam : ℵ₀ ≤ lam) (hcl : lam.ord.cof = Order.succ τ) {J : Type u} (hJ : #J = τ.ord.cof) :
    ¬ Arrow lam 2 (fun i : Option J => i.elim lam (fun _ => 3)) := by
  classical
  intro hA
  obtain ⟨X, _, _, hX, hXi⟩ : ∃ (X : Type u) (_ : LinearOrder X) (_ : WellFoundedLT X),
      #X = Order.succ τ ∧ ∀ x : X, #(Iio x) < #X :=
    ⟨(Order.succ τ).ord.ToType, inferInstance, inferInstance, by simp, fun x => mk_Iio_lt x (by simp)⟩
  obtain ⟨e, he1, he2⟩ := exists_pair_coloring hτ hcof h2 hX hXi hJ
  obtain ⟨B, hB⟩ := exists_blocks (hX.trans hcl.symm)
  obtain ⟨f, hf⟩ := exists_lift B e
  obtain ⟨i, H, hH, hH1⟩ := hA lam.ord.ToType (by simp) f
  have hpair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {x, y} = i := fun x hx y hy hxy =>
    hH1 _ (Finset.card_pair hxy) (by simp [insert_subset_iff, hx, hy])
  cases i with
  | none =>
    -- the blocks that `H` meets are homogeneous for `e`, so there are few of them
    have hD : #(B '' H) ≤ τ := by
      by_contra! hcon
      obtain ⟨A, hAD, hAc⟩ := le_mk_iff_exists_subset.1 hcon.le
      obtain ⟨t, ht⟩ := he2 A hAc
      obtain ⟨b, hb, htb⟩ : ∃ b ∈ B '' H, t < b := by
        by_contra! h
        have h1 : B '' H ⊆ Iic t := h
        exact absurd ((mk_le_mk_of_subset h1).trans (mk_Iic_le_of hτ (Order.lt_succ_iff.1 (hX ▸ hXi t))))
          (not_le.2 hcon)
      obtain ⟨a, haA, hab, hne⟩ := ht b htb
      obtain ⟨x, hx, rfl⟩ := hAD haA
      obtain ⟨y, hy, rfl⟩ := hb
      refine hne ?_
      rw [← (hf x y).1 hab]
      exact hpair x hx y hy (by rintro rfl; exact lt_irrefl _ hab)
    have h1 := hB (B '' H) (by rw [hX]; exact Order.lt_succ_iff.2 hD)
    have h2 : #H ≤ #{x | B x ∈ B '' H} := mk_le_mk_of_subset fun x hx => mem_image_of_mem B hx
    rw [hH] at h2
    exact absurd h2 (not_le.2 h1)
  | some j =>
    have hinj : InjOn B H := fun x hx y hy h => by
      by_contra hxy
      have := hpair x hx y hy hxy
      rw [(hf x y).2 h] at this
      exact absurd this (by simp)
    have hc : #(B '' H) = (3 : ℕ) := (mk_image_eq_of_injOn _ _ hinj).trans (by simpa using hH)
    obtain ⟨t, ht, ht3⟩ := mk_set_eq_nat_iff_finset.1 hc
    let x := t.orderEmbOfFin ht3
    have key : ∀ {p q : Fin 3}, p < q → e (x p) (x q) = some j := fun {p q} h => by
      have hlt : x p < x q := x.strictMono h
      have hx : ∀ p, x p ∈ B '' H := fun p => ht ▸ t.orderEmbOfFin_mem ht3 p
      obtain ⟨a, ha, hap⟩ := hx p
      obtain ⟨b, hb, hbq⟩ := hx q
      rw [← hap, ← hbq] at hlt ⊢
      rw [← (hf a b).1 hlt]
      exact hpair a ha b hb (by rintro rfl; exact lt_irrefl _ hlt)
    exact he1 (x 0) (x 1) (x 2) (x.strictMono (by decide)) (x.strictMono (by decide)) j
      ⟨key (by decide), key (by decide), key (by decide)⟩

/-! ### The relation of Formal Conjectures -/

/-- The targets `(a, b, b, b, …)`, indexed by `ω`. -/
noncomputable def targets (a b : Cardinal.{u}) : (ω : Ordinal.{u}).ToType → Cardinal.{u} :=
  fun i => if Ordinal.typein (α := (ω : Ordinal.{u}).ToType) (· < ·) i = 0 then a else b

/-- The colours `ω` and `Option ℕ`; the first colour is `none`. -/
theorem exists_colour_equiv : ∃ E : (ω : Ordinal.{u}).ToType ≃ Option (ULift.{u} ℕ),
    ∀ a b i, (E i).elim a (fun _ => b) = targets a b i := by
  classical
  obtain ⟨o, ho⟩ := typein_surj (α := (ω : Ordinal.{u}).ToType) (· < ·) (o := 0) (by simp [omega0_pos])
  have hc : #{i : (ω : Ordinal.{u}).ToType // i ≠ o} = #(ULift.{u} ℕ) := by
    have : Infinite (ω : Ordinal.{u}).ToType := by rw [infinite_iff]; simp
    have : Countable (ω : Ordinal.{u}).ToType := by rw [← mk_le_aleph0_iff]; simp
    have : Infinite {i : (ω : Ordinal.{u}).ToType // i ≠ o} := (finite_singleton o).infinite_compl.to_subtype
    rw [mk_eq_aleph0, mk_eq_aleph0]
  obtain ⟨g⟩ := Cardinal.eq.1 hc
  refine ⟨(Equiv.optionSubtypeNe o).symm.trans (Equiv.optionCongr g), fun a b i => ?_⟩
  by_cases h : i = o
  · subst h; simp [targets, ho]
  · have h1 : typein (α := (ω : Ordinal.{u}).ToType) (· < ·) i ≠ 0 := fun h0 => h (typein_injective _ (h0.trans ho.symm))
    simp [targets, h1, Equiv.optionSubtypeNe_symm_of_ne h]

/-- The negative relation for pairs, for the relation of Formal Conjectures and countably many colours. -/
theorem not_pairs {lam μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ)
    (hlam : ℵ₀ ≤ lam) (hcl : lam.ord.cof = Order.succ μ) :
    ¬ Combinatorics.cardinalPartitionRel lam 2 ω (targets lam 3) := by
  intro h
  obtain ⟨E, hE⟩ := exists_colour_equiv.{u}
  have : Nonempty (ω : Ordinal.{u}).ToType := ⟨E.symm none⟩
  exact not_arrow_pairs hμ.le (hcof ▸ hμ) h2 hlam hcl (J := ULift.{u} ℕ) (by simp [hcof])
    ((cardinalPartitionRel_iff.1 h).congr E (hE lam 3))

/-- The two relations of Theorem 1 of Part I of the supplement refute the statement of Formal Conjectures. -/
theorem not_statement {lam μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ)
    (hlam : ℵ₀ ≤ lam) (hcl : lam.ord.cof = Order.succ μ)
    (hpos : Arrow (2 ^ lam) 3 (fun i : Option (ULift.{u} ℕ) => i.elim lam (fun _ => 4))) : ¬ Statement.{u} := by
  intro hS
  obtain ⟨E, hE⟩ := exists_colour_equiv.{u}
  have : Nonempty (ω : Ordinal.{u}).ToType := ⟨E.symm none⟩
  refine not_pairs hμ hcof h2 hlam hcl (hS 2 le_rfl lam hlam ω (natCast_lt_omega0 2).le (targets lam 3) (fun i => ?_) ?_)
  · unfold targets
    split_ifs
    · exact natCast_lt_aleph0.trans_le hlam
    · norm_num
  · refine cardinalPartitionRel_iff.2 (hpos.congr E.symm fun i => ?_)
    have h := hE lam 3 (E.symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    cases i with
    | none => exact add_one_eq hlam
    | some n => change (3 : Cardinal.{u}) + 1 = 4; norm_num

end Erdos1167
