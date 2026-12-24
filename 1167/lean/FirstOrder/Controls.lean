import FirstOrder.Final

/-!
# Controls for the sentence `Q`, the axioms and the calculus

These theorems are not used in the proofs. They help to read the statements in `Final.lean`.

* `realize_Q`: what `Q` says in an **arbitrary** structure `(M, E)`, in plain words, without variables that are numbers. (`FO.faithful` is about the universe of sets only.)
* `realize_extensionality`, …, `realize_AC`: the same for the axioms of ZFC.
* `derives_iff`: for theories that contain ZF, `Derives T φ` holds if and only if `φ` is true in all countable models of `T`. So the calculus is not too weak and not too strong.
* `forced_in_V₀`: the first half of `CohenSupercompact` is forced by some forcing notion, for `#L` any uncountable regular strong limit cardinal.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula
open Erdos1176.Sent (bAll bEx isOmega injects inductive' ZFC)

namespace Erdos1167.FO.Controls
variable {M : Type*} (E : M → M → Prop)

/-- `a ⊆ b`. -/
def Sub (a b : M) := ∀ x, E x a → E x b
/-- `p = {x, y}`. -/
def IsPair (p x y : M) := ∀ z, E z p ↔ (z = x ∨ z = y)
/-- `p = (x, y) = {{x}, {x, y}}`. -/
def IsOPair (p x y : M) := ∃ a b, IsPair E a x x ∧ IsPair E b x y ∧ IsPair E p a b
/-- `(x, y) ∈ f`. -/
def Edge (f x y : M) := ∃ p, E p f ∧ IsOPair E p x y
/-- `f` is a function with domain `d`. -/
def FunOn (f d : M) := (∀ p, E p f → ∃ x y, E x d ∧ IsOPair E p x y) ∧ ∀ x, E x d → ∃ y, Edge E f x y ∧ ∀ y', Edge E f x y' → y' = y
/-- `f` is an injection from `d` to `r`. -/
def IsInj (f d r : M) := (FunOn E f d ∧ ∀ x y, E x d → Edge E f x y → E y r) ∧ ∀ x x' y, E x d → E x' d → Edge E f x y ∧ Edge E f x' y → x = x'
/-- `b = a ∪ {a}`. -/
def IsSucc (b a : M) := ∀ x, E x b ↔ (E x a ∨ x = a)
/-- `z` contains the empty set and is closed under `a ↦ a ∪ {a}`. -/
def Inductive (z : M) := (∃ e, E e z ∧ ∀ x, ¬ E x e) ∧ ∀ y, E y z → ∃ s, E s z ∧ IsSucc E s y
/-- `w = ω`: the least inductive set. -/
def IsOmega (w : M) := Inductive E w ∧ ∀ z, Inductive E z → Sub E w z
/-- `a` has two different members. -/
def Two (a : M) := ∃ x, E x a ∧ ∃ y, E y a ∧ x ≠ y
/-- `a` is the set of all subsets of `L`. -/
def IsPow (a L : M) := ∀ x, E x a ↔ Sub E x L
/-- There is a bijection from `k` to `s`. -/
def Size (k s : M) := ∃ f, IsInj E f k s ∧ ∀ y, E y s → ∃ x, E x k ∧ Edge E f x y
/-- `F` assigns to every `s ⊆ X` with `|s| = k` exactly one `i`, and `i ∈ Γ`. -/
def Colouring (F X k Γ : M) := ∀ s, Sub E s X ∧ Size E k s → ∃ i, E i Γ ∧ ∀ j, Edge E F s j ↔ j = i
/-- All `s ⊆ Y` with `|s| = k` have the colour `i`. -/
def Homog (F Y k i : M) := ∀ s, Sub E s Y ∧ Size E k s → Edge E F s i
/-- `|T| ≤ |Y|`. -/
def Le (T Y : M) := ∃ f, IsInj E f T Y
/-- `|T| + 1 ≤ |Y|`: there is an injection that is not onto. -/
def Le1 (T Y : M) := ∃ f, IsInj E f T Y ∧ ∃ y, E y Y ∧ ∀ x, E x T → ¬ Edge E f x y
/-- `X → (T_i)^k_{i ∈ Γ}`, where `R T Y` compares the size of a target with that of a homogeneous set. -/
def Arrow (R : M → M → Prop) (X k Γ T : M) := ∀ F, Colouring E F X k Γ → ∃ i, E i Γ ∧ ∃ t, Edge E T i t ∧ ∃ Y, Sub E Y X ∧ R t Y ∧ Homog E F Y k i

variable {n : ℕ} (v : Fin n → M)
local macro "go" : tactic => `(tactic| (simp [Realize, Fin.snoc, Fin.castPred, Fin.castLT, Function.comp_def, ← iff_def]))
theorem realize_subset (a b : Fin n) : Realize E v (subset a b) ↔ Sub E (v a) (v b) := by unfold subset Sub; go
theorem realize_unorderedPair (p x y : Fin n) : Realize E v (unorderedPair p x y) ↔ IsPair E (v p) (v x) (v y) := by unfold unorderedPair IsPair; go
theorem realize_orderedPair (p x y : Fin n) : Realize E v (orderedPair p x y) ↔ IsOPair E (v p) (v x) (v y) := by
  unfold orderedPair IsOPair; simp only [realize_rename, Realize, realize_unorderedPair]; go
theorem realize_edge (p x y : Fin n) : Realize E v (edge p x y) ↔ Edge E (v p) (v x) (v y) := by
  unfold edge Edge; simp only [realize_rename, Realize, realize_orderedPair]; go
theorem realize_functionOn (f d : Fin n) : Realize E v (functionOn f d) ↔ FunOn E (v f) (v d) := by
  unfold functionOn FunOn; simp only [realize_rename, Realize, realize_orderedPair, realize_edge]; go
theorem realize_injection (f d r : Fin n) : Realize E v (injection f d r) ↔ IsInj E (v f) (v d) (v r) := by
  unfold injection mapsTo IsInj; simp only [realize_rename, Realize, realize_functionOn, realize_edge]; go
theorem realize_successor (b a : Fin n) : Realize E v (successor b a) ↔ IsSucc E (v b) (v a) := by unfold successor IsSucc; go
theorem realize_bAll (a : Fin n) (φ : Formula (n + 1)) : Realize E v (bAll a φ) ↔ ∀ x, E x (v a) → Realize E (Fin.snoc v x) φ := by simp [bAll, Realize]
theorem realize_bEx (a : Fin n) (φ : Formula (n + 1)) : Realize E v (bEx a φ) ↔ ∃ x, E x (v a) ∧ Realize E (Fin.snoc v x) φ := by simp [bEx, Realize]
theorem realize_inductive (z : Fin n) : Realize E v (inductive' z) ↔ Inductive E (v z) := by
  unfold inductive' Inductive empty; simp only [realize_rename, Realize, realize_successor, realize_bAll, realize_bEx]; go
theorem realize_isOmega (z : Fin n) : Realize E v (isOmega z) ↔ IsOmega E (v z) := by
  unfold isOmega IsOmega; simp only [realize_rename, Realize, realize_inductive, realize_subset]; go
theorem realize_injects (a b : Fin n) : Realize E v (injects a b) ↔ Le E (v a) (v b) := by
  unfold injects Le; simp only [realize_rename, Realize, realize_injection]; go
theorem realize_two (a : Fin n) : Realize E v (two a) ↔ Two E (v a) := by
  unfold two Two; simp only [realize_rename, Realize, realize_bEx]; go
theorem realize_isPow (a L : Fin n) : Realize E v (isPow a L) ↔ IsPow E (v a) (v L) := by
  unfold isPow IsPow; simp only [realize_rename, Realize, realize_subset]; go
theorem realize_size (a L : Fin n) : Realize E v (size a L) ↔ Size E (v a) (v L) := by
  unfold size Size; simp only [realize_rename, Realize, realize_injection, realize_bAll, realize_bEx, realize_edge]; go
theorem realize_colouring (F X k Γ : Fin n) : Realize E v (colouring F X k Γ) ↔ Colouring E (v F) (v X) (v k) (v Γ) := by
  unfold colouring Colouring; simp only [realize_rename, Realize, realize_subset, realize_size, realize_bEx, realize_edge]; go
theorem realize_homog (F X k Γ : Fin n) : Realize E v (homog F X k Γ) ↔ Homog E (v F) (v X) (v k) (v Γ) := by
  unfold homog Homog; simp only [realize_rename, Realize, realize_subset, realize_size, realize_edge]; go
theorem realize_injects1 (a b : Fin n) : Realize E v (injects1 a b) ↔ Le1 E (v a) (v b) := by
  unfold injects1 Le1; simp only [realize_rename, Realize, realize_injection, realize_bAll, realize_bEx, realize_edge]; go
theorem realize_arrow (X k Γ T : Fin n) : Realize E v (arrow X k Γ T) ↔ Arrow E (Le E) (v X) (v k) (v Γ) (v T) := by
  unfold arrow Arrow; simp only [realize_rename, Realize, realize_colouring, realize_bEx, realize_edge, realize_subset, realize_injects, realize_homog]; go
theorem realize_arrow1 (X k Γ T : Fin n) : Realize E v (arrow1 X k Γ T) ↔ Arrow E (Le1 E) (v X) (v k) (v Γ) (v T) := by
  unfold arrow1 Arrow; simp only [realize_rename, Realize, realize_colouring, realize_bEx, realize_edge, realize_subset, realize_injects1, realize_homog]; go

/-- `Q` in an arbitrary structure. -/
theorem realize_Q : Realize E Fin.elim0 Q ↔ ∀ ω, IsOmega E ω → ∀ r, E r ω → Two E r → ∀ r', IsSucc E r' r → ∀ L, Le E ω L → ∀ Γ, Two E Γ →
    ∀ T, FunOn E T Γ → (∀ i t, Edge E T i t → Le E r' t) → ∀ Pw, IsPow E Pw L → Arrow E (Le1 E) Pw r' Γ T → Arrow E (Le E) L r Γ T := by
  unfold Q; simp only [Realize, realize_isOmega, realize_bAll, realize_two, realize_successor, realize_injects, realize_functionOn, realize_edge, realize_isPow, realize_arrow, realize_arrow1]; go

/-! ## The axioms, in an arbitrary structure -/
theorem realize_extensionality : Realize E Fin.elim0 extensionality ↔ ∀ a b, (∀ x, E x a ↔ E x b) → a = b := by unfold extensionality; go
theorem realize_emptySet : Realize E Fin.elim0 emptySet ↔ ∃ a, ∀ x, ¬ E x a := by unfold emptySet empty; go
theorem realize_pairing : Realize E Fin.elim0 pairing ↔ ∀ a b, ∃ p, ∀ z, E z p ↔ (z = a ∨ z = b) := by unfold pairing; simp only [Realize, realize_unorderedPair]; go; rfl
theorem realize_union : Realize E Fin.elim0 union ↔ ∀ A, ∃ U, ∀ x, E x U ↔ ∃ y, E y A ∧ E x y := by unfold union; simp only [Realize]; simp [Fin.snoc, Fin.castPred, Fin.castLT, iff_def]
theorem realize_powerSet : Realize E Fin.elim0 powerSet ↔ ∀ A, ∃ P, ∀ x, E x P ↔ ∀ z, E z x → E z A := by unfold powerSet; simp only [Realize, realize_subset]; go; rfl
theorem realize_infinity : Realize E Fin.elim0 infinity ↔ ∃ I, (∃ e, E e I ∧ ∀ x, ¬ E x e) ∧ ∀ x, E x I → ∃ s, E s I ∧ ∀ z, E z s ↔ (E z x ∨ z = x) := by
  unfold infinity empty; simp only [Realize, realize_successor]; go; rfl
theorem realize_foundation : Realize E Fin.elim0 foundation ↔ ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a := by unfold foundation nonempty; go
theorem realize_AC : Realize E Fin.elim0 AC ↔ ∀ A, (∀ a, E a A → ∃ x, E x a) → ∃ c, FunOn E c A ∧ ∀ a, E a A → ∃ y, Edge E c a y ∧ E y a := by
  unfold AC choiceOn nonempty; simp only [Realize, realize_rename, realize_functionOn, realize_edge]; go

/-- The schema of separation: `φ` is any formula, with parameters `v`. -/
theorem realize_separation {n} (φ : Formula (n + 1)) :
    Realize E Fin.elim0 (separation φ) ↔ ∀ (v : Fin n → M) (a : M), ∃ b, ∀ x, E x b ↔ E x a ∧ Realize E (Fin.snoc v x) φ := SetLanguage.realize_separation E φ
/-- The schema of replacement: `φ` is any formula, with parameters `v`. If for every `x ∈ a` there is exactly one `y` with `φ(x, y)`, these `y` form a set. -/
theorem realize_replacement {n} (φ : Formula (n + 2)) :
    Realize E Fin.elim0 (replacement φ) ↔ ∀ (v : Fin n → M) (a : M), (∀ x, E x a → ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) φ ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) φ → z = y) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Realize E (Fin.snoc (Fin.snoc v x) y) φ := SetLanguage.realize_replacement E φ

/-! ## The calculus -/

open OAI.PartitionConsistency.Completeness

private theorem at_raise (T : Theory) (n : ℕ) : Formula.raise '' (T.at n) = T.at (n + 1) := by
  unfold Theory.at Formula.raise
  rw [Set.image_image]
  refine Set.image_congr fun ψ _ => ?_
  rw [Formula.rename_comp]
  congr 1
  exact funext fun i => i.elim0
private theorem complete0 {T : Theory} (hT : SetLanguage.ZF ⊆ T) (φ : Sentence)
    (h : ∀ (M : Type) (_ : Countable M) (E : M → M → Prop), (∀ ψ ∈ T, Realize E Fin.elim0 ψ) → Realize E Fin.elim0 φ) : Derives T φ := by
  by_contra hno
  have hc : Consistent (T ∪ {φ.neg}) := by
    intro n
    induction n with
    | zero =>
      intro hd
      have hid : (T ∪ {φ.neg}).at 0 = T ∪ {φ.neg} := by
        have : (Fin.elim0 : Fin 0 → Fin 0) = id := funext fun i => i.elim0
        simp only [Theory.at, this]
        ext ψ
        simp [Formula.rename_id]
      rw [hid] at hd
      exact hno (.classical (hd.weaken (by rintro x (h | h); exact Or.inr h; exact Or.inl h)))
    | succ n ih =>
      intro hd
      refine ih ?_
      have h2 : Derives ((T ∪ {φ.neg}).at n) (Formula.rename Fin.elim0 SetLanguage.emptySet) := .hyp ⟨_, Or.inl (hT .emptySet), rfl⟩
      unfold SetLanguage.emptySet at h2
      simp only [Formula.rename] at h2
      refine .exE h2 (.botE (hd.weaken ?_))
      rw [at_raise]
      exact Set.subset_insert _ _
  obtain ⟨M, -, hM, E, hE⟩ := (consistent_iff_has_countable_model _).mp hc
  exact hE φ.neg (Or.inr rfl) (h M hM E fun ψ hψ => hE ψ (Or.inl hψ))

/-- **`Derives` is sound and complete** for theories that contain ZF. -/
theorem derives_iff {T : Theory} (hT : SetLanguage.ZF ⊆ T) (φ : Sentence) : Derives T φ ↔
    ∀ (M : Type) (_ : Countable M) (E : M → M → Prop), (∀ ψ ∈ T, Realize E Fin.elim0 ψ) → Realize E Fin.elim0 φ :=
  ⟨fun h _ _ E hE => h.sound E _ hE, complete0 hT φ⟩

/-! ## The hypothesis -/

open Cardinal Set

/-- The formula in `CohenSupercompact` is forced by some forcing notion: take `L = lam.ord.ToType`, for `lam` regular, uncountable and a strong limit, and `K`, `B`, `D` as in
`forced_PhiV`. -/
theorem forced_in_V₀ {lam : Cardinal.{0}} (h1 : lam.IsRegular) (h2 : ℵ₀ < lam) (h3 : ∀ c < lam, 2 ^ c < lam) :
    ∃ (K L B : Type) (_ : LinearOrder K) (_ : LinearOrder L) (D : Systems K L B) (P : Type) (_ : Preorder P), Nonempty P ∧ #L = lam ∧ (PhiV K L B D).Forced P := by
  have hL : #lam.ord.ToType = lam := mk_ord_toType _
  exact ⟨_, lam.ord.ToType, _, _, inferInstance, _, Cond (cohenW #lam.ord.ToType 3) #lam.ord.ToType, inferInstance,
    ⟨⟨∅, by simpa [hL] using h1.pos, fun _ => True⟩⟩, hL,
    forced_PhiV (by rwa [hL]) (by rwa [hL]) (fun a => mk_Iio_lt a (by rw [hL, Ordinal.type_toType])) (by rwa [hL])⟩

end Erdos1167.FO.Controls
