import Erdos1167.Names
import Erdos1167.ErdosRado

/-!
# Levels, branches and clusters (compare sections 5 and 6 of Part I of the supplement)
-/

open Cardinal Set
universe u
namespace Erdos1167

open PName

/-! ### General lemmas -/

/-- Definition by well-founded recursion. -/
theorem exists_fix {J : Type u} {β : Type*} [LinearOrder J] [WellFoundedLT J]
    (G : ∀ j : J, (Iio j → β) → β) : ∃ f : J → β, ∀ j, f j = G j (fun i => f i.1) := by
  let R : J → J → Prop := (· < ·)
  have hwf : WellFounded R := wellFounded_lt
  refine ⟨hwf.fix (fun j ih => G j (fun i => ih i.1 i.2)), fun j => ?_⟩
  rw [hwf.fix_eq]

section Card
variable {L : Type u} [LinearOrder L]

/-- A small subset of `L` is bounded. -/
theorem exists_gt_of_small [Nonempty L] (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    (s : Set L) (hs : #s < #L) : ∃ d, ∀ x ∈ s, x < d := by
  by_contra hcon
  push Not at hcon
  have hsub : (univ : Set L) ⊆ ⋃ x : s, Iic x.1 := by
    intro d _
    obtain ⟨x, hx, hd⟩ := hcon d
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hd⟩
  have hIic : ∀ x : L, #(Iic x) < #L := by
    intro x
    have : Iic x = insert x (Iio x) := by ext z; simp [le_iff_eq_or_lt]
    rw [this]
    exact (mk_insert_le).trans_lt (add_lt_of_lt hL.aleph0_le (hLi x)
      (one_lt_aleph0.trans_le hL.aleph0_le))
  have hlt : #(⋃ x : s, Iic x.1 : Set L) < #L := by
    refine (mk_iUnion_le_sum_mk).trans_lt ?_
    exact sum_lt_of_isRegular hL hs fun x => hIic x.1
  have : #L ≤ #(⋃ x : s, Iic x.1 : Set L) := by
    rw [← mk_univ (α := L)]; exact mk_le_mk_of_subset hsub
  exact absurd hlt (not_lt.2 this)

end Card

/-! ### The standing assumptions -/

/-- Assumptions on `lam = #L`, `chi = #I` and the number `#Γ` of colours. -/
structure Sizes (L I Γ : Type u) [LinearOrder L] [LinearOrder I] : Prop where
  hL : (#L).IsRegular
  hLi : ∀ a : L, #(Iio a) < #L
  hLs : ∀ c < #L, 2 ^ c < #L
  hI : (#I).IsRegular
  hIi : ∀ i : I, #(Iio i) < #I
  hIL : #I < #L
  hΓ : 2 ^ #Γ < #I
  hΓ0 : ℵ₀ ≤ #Γ

namespace Sizes
variable {L I Γ : Type u} [LinearOrder L] [LinearOrder I] (h : Sizes L I Γ)
include h

theorem ΓI : #Γ < #I := (cantor _).trans h.hΓ
theorem ΓL : #Γ < #L := h.ΓI.trans h.hIL
theorem I0 : ℵ₀ ≤ #I := h.hI.aleph0_le
theorem L0 : ℵ₀ ≤ #L := h.hL.aleph0_le
theorem L1 : ℵ₀ < #L := h.I0.trans_lt h.hIL

theorem fun_le {X : Type u} (hX : #X ≤ 2 ^ #I) : #(I → X) ≤ 2 ^ #I := by
  calc #(I → X) = #X ^ #I := by simp
    _ ≤ (2 ^ #I) ^ #I := power_le_power_right hX
    _ = 2 ^ (#I * #I) := by rw [power_mul]
    _ = 2 ^ #I := by rw [mul_eq_self h.I0]

theorem Γ_le : #Γ ≤ 2 ^ #I := h.ΓI.le.trans (cantor _).le

theorem R_le : #(I → Γ) ≤ 2 ^ #I := h.fun_le h.Γ_le

theorem RR_le : #((I → Γ) × (I → Γ)) ≤ 2 ^ #I := by
  have h0 : ℵ₀ ≤ (2 : Cardinal.{u}) ^ #I := h.I0.trans (cantor _).le
  calc #((I → Γ) × (I → Γ)) = #(I → Γ) * #(I → Γ) := by rw [mul_def]
    _ ≤ 2 ^ #I * 2 ^ #I := mul_le_mul' h.R_le h.R_le
    _ = 2 ^ #I := mul_eq_self h0

theorem A_le : #(I → (I → Γ) × (I → Γ)) ≤ 2 ^ #I := h.fun_le h.RR_le

theorem small {X : Type u} (hX : #X ≤ 2 ^ #I) : #X < #L := hX.trans_lt (h.hLs _ h.hIL)

theorem card_PName {F : Filter L} (S : MagidorSystem L I F) (a : L) {X : Type u} (hX : #X < #L) :
    #(PName (S.Q a) X) < #L :=
  (PName.card_le _ _).trans_lt (h.hLs _ (mul_lt_of_lt h.L0 (S.card_Q a) hX))

end Sizes

/-! ### The names `E(z;y)` and `a(y)` (section 5 of Part I of the supplement) -/

section Defs
variable {K L I Γ : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder I] {F : Filter L}
  (S : MagidorSystem L I F) (hs : Sizes L I Γ)

/-- `E(z;y)`: the name for the function `i ↦ ε_y(z)^{c_i}[G]`. -/
noncomputable def E (ε : ∀ a, PName (S.Q a) Γ) : PName S.M (I → Γ) :=
  S.seq hs.Γ_le (fun i => S.ev ε i)

/-- `a(y)`: the name for the function `i ↦ (a^<_i(y), a^>_i(y))`. -/
noncomputable def aN (al ar : ∀ a, PName (S.Q a) (I → Γ)) : PName S.M (I → (I → Γ) × (I → Γ)) :=
  S.seq hs.RR_le (fun i => S.ev (fun a => (al a).pair (ar a)) i)

/-- `w` is typical for `(k, y, Z, a)`. -/
structure Typ (c : Finset K → PName S.M Γ) (X : Fin 3 → Set K)
    (ε : K → K → ∀ a, PName (S.Q a) Γ) (e : K → ∀ a, PName (S.Q a) Γ)
    (al ar : K → ∀ a, PName (S.Q a) (I → Γ)) (k : Fin 3) (y : K) (Z : Set K) (a : L) (w : K) :
    Prop where
  mem : w ∈ X k
  lt : w < y
  pos : SamePos Z w y
  h1 : ∀ z ∈ Z, S.dec hs.ΓL (c {z, w, y}) a = ε y z a
  h2 : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → S.dec hs.ΓL (c {z, z', w}) a = S.dec hs.ΓL (c {z, z', y}) a
  h3 : 1 ≤ k → (∀ z ∈ Z, S.dec (hs.small hs.R_le) (E S hs (ε z w)) a =
        S.dec (hs.small hs.R_le) (E S hs (ε z y)) a ∧
      S.dec (hs.small hs.R_le) (E S hs (ε w z)) a = S.dec (hs.small hs.R_le) (E S hs (ε y z)) a) ∧
    S.dec (hs.small hs.R_le) (E S hs (ε y w)) a = al y a ∧
    S.dec (hs.small hs.R_le) (E S hs (ε w y)) a = ar y a ∧ ε y w a = e y a
  h4 : k = 2 → S.dec (hs.small hs.A_le) (aN S hs (al w) (ar w)) a =
    S.dec (hs.small hs.A_le) (aN S hs (al y) (ar y)) a

/-- The data provided by the principle of typical points for the colouring `c`. -/
structure Data (c : Finset K → PName S.M Γ) where
  X : Fin 3 → Set K
  Y : Fin 3 → Set K
  ε : K → K → ∀ a, PName (S.Q a) Γ
  e : K → ∀ a, PName (S.Q a) Γ
  al : K → ∀ a, PName (S.Q a) (I → Γ)
  ar : K → ∀ a, PName (S.Q a) (I → Γ)
  ne : (Y 2).Nonempty
  YX : ∀ k, Y k ⊆ X k
  X1 : X 1 ⊆ Y 0
  X2 : X 2 ⊆ Y 1
  typ : ∀ k, ∀ y ∈ Y k, ∀ Z ⊆ X k, y ∉ Z → #Z < #L → ∀ a,
    ∃ w, Typ S hs c X ε e al ar k y Z a w

theorem exists_data (hTP : TypicalPoints K L) (c : Finset K → PName S.M Γ) :
    Nonempty (Data S hs c) := by
  obtain ⟨X, Y, ε, e, al, ar, h1, h2, h3, h4, h5⟩ := hTP (fun a => PName (S.Q a) Γ)
    (fun a => PName (S.Q a) (I → Γ)) (fun a => PName (S.Q a) (I → (I → Γ) × (I → Γ)))
    (fun a => hs.card_PName S a hs.ΓL) (fun a => hs.card_PName S a (hs.small hs.R_le))
    (fun a => hs.card_PName S a (hs.small hs.A_le))
    (fun t a => S.dec hs.ΓL (c t) a) (fun ε a => S.dec (hs.small hs.R_le) (E S hs ε) a)
    (fun al ar a => S.dec (hs.small hs.A_le) (aN S hs al ar) a)
  refine ⟨⟨X, Y, ε, e, al, ar, h1, h2, h3, h4, fun k y hy Z hZ hyZ hZs a => ?_⟩⟩
  obtain ⟨w, hw, a1, a2, a3, a4, a5, a6⟩ := h5 k y hy Z hZ hyZ hZs a
  exact ⟨w, hw, a1, a2, a3, a4, a5, a6⟩

end Defs

/-! ### Making all relevant names safe -/

theorem card_finset_lt {K : Type u} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) {V : Set K} (hV : #V < c) :
    #{t : Finset K | (t : Set K) ⊆ V} < c := by
  classical
  have h1 : #{t : Finset K | (t : Set K) ⊆ V} ≤ #(Finset V) := by
    refine mk_le_of_injective (f := fun t => t.1.subtype (· ∈ V)) ?_
    intro t t' h
    apply Subtype.ext
    ext x
    have hx : ∀ hxV : x ∈ V, (⟨x, hxV⟩ : V) ∈ t.1.subtype (· ∈ V) ↔
        (⟨x, hxV⟩ : V) ∈ t'.1.subtype (· ∈ V) := fun hxV => by
      have := congrArg (fun s : Finset V => (⟨x, hxV⟩ : V) ∈ s) h
      exact iff_of_eq this
    constructor
    · intro hxt
      simpa using (hx (t.2 hxt)).1 (by simpa using hxt)
    · intro hxt
      simpa using (hx (t'.2 hxt)).2 (by simpa using hxt)
  refine h1.trans_lt ?_
  rcases finite_or_infinite V with hfin | hinf
  · exact (lt_aleph0_of_finite _).trans_le hc
  · rwa [mk_finset_of_infinite]

section Good
variable {K L I Γ : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder I] {F : Filter L}
  {S : MagidorSystem L I F} {hs : Sizes L I Γ} {c : Finset K → PName S.M Γ} (D : Data S hs c)

/-- The measure one set on which all relevant names built from points of `V` are computed by their
`Q a`-names. -/
def Bset (V : Set K) (a : L) : Set L :=
  {x | (∀ t : Finset K, ↑t ⊆ V → x ∈ S.bset hs.ΓL (c t) a) ∧
    (∀ y ∈ V, ∀ z ∈ V, x ∈ S.bset (hs.small hs.R_le) (E S hs (D.ε y z)) a) ∧
    (∀ y ∈ V, x ∈ S.bset (hs.small hs.A_le) (aN S hs (D.al y) (D.ar y)) a)}

theorem Bset_mem (hF : CardinalInterFilter F #L) {V : Set K} (hV : #V < #L) (a : L) :
    Bset D V a ∈ F := by
  have h1 : ∀ᶠ x in F, ∀ t : {t : Finset K | (t : Set K) ⊆ V}, x ∈ S.bset hs.ΓL (c t.1) a :=
    (Filter.eventually_cardinal_forall (card_finset_lt hs.L0 hV)).2 fun t =>
      S.bset_mem hs.ΓL (c t.1) a
  have h2 : ∀ᶠ x in F, ∀ y : V, ∀ z : V,
      x ∈ S.bset (hs.small hs.R_le) (E S hs (D.ε y z)) a :=
    (Filter.eventually_cardinal_forall hV).2 fun y =>
      (Filter.eventually_cardinal_forall hV).2 fun z =>
        S.bset_mem (hs.small hs.R_le) (E S hs (D.ε y z)) a
  have h3 : ∀ᶠ x in F, ∀ y : V, x ∈ S.bset (hs.small hs.A_le) (aN S hs (D.al y) (D.ar y)) a :=
    (Filter.eventually_cardinal_forall hV).2 fun y =>
      S.bset_mem (hs.small hs.A_le) (aN S hs (D.al y) (D.ar y)) a
  filter_upwards [h1, h2, h3] with x a1 a2 a3
  exact ⟨fun t ht => a1 ⟨t, ht⟩, fun y hy z hz => a2 ⟨y, hy⟩ ⟨z, hz⟩, fun y hy => a3 ⟨y, hy⟩⟩

/-- `p ⊩ a = c_i`, and all names built from points of `V` are safe above `a`. -/
def Good (p : S.M) (a : L) (i : I) (V : Set K) : Prop := S.Safe p a i (Bset D V a)

variable {D} {p : S.M} {a : L} {i : I} {V : Set K}

theorem Good.mono {p' : S.M} (h : Good D p a i V) (hp : p' ≤ p) : Good D p' a i V :=
  MagidorSystem.Safe.mono h hp

theorem Good.c_eqv (h : Good D p a i V) {t t' : Finset K} (ht : ↑t ⊆ V) (ht' : ↑t' ⊆ V)
    (hd : S.dec hs.ΓL (c t) a = S.dec hs.ΓL (c t') a) : Eqv (c t) (c t') p :=
  MagidorSystem.Safe.eqv_of_dec _ h (fun _ hx => hx.1 t ht) (fun _ hx => hx.1 t' ht') hd

theorem Good.c_ev (h : Good D p a i V) {t : Finset K} (ht : ↑t ⊆ V)
    {ε : ∀ a, PName (S.Q a) Γ} (hd : S.dec hs.ΓL (c t) a = ε a) : Eqv (c t) (S.ev ε i) p :=
  MagidorSystem.Safe.eqv_ev _ h (fun _ hx => hx.1 t ht) hd

theorem Good.E_eqv (h : Good D p a i V) {y z y' z' : K} (hy : y ∈ V) (hz : z ∈ V) (hy' : y' ∈ V)
    (hz' : z' ∈ V) (hd : S.dec (hs.small hs.R_le) (E S hs (D.ε y z)) a =
      S.dec (hs.small hs.R_le) (E S hs (D.ε y' z')) a) :
    Eqv (E S hs (D.ε y z)) (E S hs (D.ε y' z')) p :=
  MagidorSystem.Safe.eqv_of_dec _ h (fun _ hx => hx.2.1 y hy z hz)
    (fun _ hx => hx.2.1 y' hy' z' hz') hd

theorem Good.E_ev (h : Good D p a i V) {y z : K} (hy : y ∈ V) (hz : z ∈ V)
    {η : ∀ a, PName (S.Q a) (I → Γ)}
    (hd : S.dec (hs.small hs.R_le) (E S hs (D.ε y z)) a = η a) :
    Eqv (E S hs (D.ε y z)) (S.ev η i) p :=
  MagidorSystem.Safe.eqv_ev _ h (fun _ hx => hx.2.1 y hy z hz) hd

theorem Good.a_eqv (h : Good D p a i V) {y y' : K} (hy : y ∈ V) (hy' : y' ∈ V)
    (hd : S.dec (hs.small hs.A_le) (aN S hs (D.al y) (D.ar y)) a =
      S.dec (hs.small hs.A_le) (aN S hs (D.al y') (D.ar y')) a) :
    Eqv (aN S hs (D.al y) (D.ar y)) (aN S hs (D.al y') (D.ar y')) p :=
  MagidorSystem.Safe.eqv_of_dec _ h (fun _ hx => hx.2.2 y hy) (fun _ hx => hx.2.2 y' hy') hd

theorem E_val {ε : ∀ a, PName (S.Q a) Γ} {f : I → Γ} (h : (E S hs ε).Val p f) (i : I) :
    (S.ev ε i).Val p (f i) :=
  MagidorSystem.seq_val h i

theorem a_val {al ar : ∀ a, PName (S.Q a) (I → Γ)} {f : I → (I → Γ) × (I → Γ)}
    (h : (aN S hs al ar).Val p f) (i : I) :
    (S.ev al i).Val p (f i).1 ∧ (S.ev ar i).Val p (f i).2 :=
  MagidorSystem.ev_pair_val (MagidorSystem.seq_val h i)

end Good

/-! ### Lemma 6.1 of Part I of the supplement: the two cases -/

/-- No condition below `p₀` forces a 4-element set to be homogeneous in a colour `≠ o`. -/
def NoFour {K Γ M : Type u} [LinearOrder K] [Preorder M] (c : Finset K → PName M Γ) (p₀ : M) (o : Γ) :
    Prop :=
  ∀ p ≤ p₀, ∀ n, ∀ s : Finset K, s.card = 4 → (∀ t ⊆ s, t.card = 3 → (c t).Val p n) → n = o

/-- It suffices to look at the four triples. -/
theorem NoFour.apply {K Γ M : Type u} [LinearOrder K] [Preorder M] {c : Finset K → PName M Γ}
    {p₀ : M} {o : Γ} (h : NoFour c p₀ o) {p : M} (hp : p ≤ p₀) {n : Γ} {x₁ x₂ x₃ x₄ : K}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (a : (c {x₁, x₂, x₃}).Val p n) (b : (c {x₁, x₂, x₄}).Val p n) (d : (c {x₁, x₃, x₄}).Val p n)
    (e : (c {x₂, x₃, x₄}).Val p n) : n = o := by
  have hcard : ({x₁, x₂, x₃, x₄} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34] <;> simp [*]
  refine h p hp n {x₁, x₂, x₃, x₄} hcard ?_
  intro t ht ht3
  have hsd : (({x₁, x₂, x₃, x₄} : Finset K) \ t).card = 1 := by
    rw [Finset.card_sdiff_of_subset ht, hcard, ht3]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hsd
  have hxs : x ∈ ({x₁, x₂, x₃, x₄} : Finset K) \ t := by rw [hx]; simp
  have ht' : t = ({x₁, x₂, x₃, x₄} : Finset K).erase x := by
    rw [← Finset.sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self ht]
  have hx4 := (Finset.mem_sdiff.1 hxs).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
  rcases hx4 with rfl | rfl | rfl | rfl
  · have : t = {x₂, x₃, x₄} := by rw [ht']; ext z; simp; grind
    rwa [this]
  · have : t = {x₁, x₃, x₄} := by rw [ht']; ext z; simp; grind
    rwa [this]
  · have : t = {x₁, x₂, x₄} := by rw [ht']; ext z; simp; grind
    rwa [this]
  · have : t = {x₁, x₂, x₃} := by rw [ht']; ext z; simp; grind
    rwa [this]

section Cases
variable {K L I Γ : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder I] {F : Filter L}
  {S : MagidorSystem L I F} {hs : Sizes L I Γ} {c : Finset K → PName S.M Γ} (D : Data S hs c)

/-- One step of the construction: from a condition with index `< i` we pass to one with index `i`
and top `a`, choose a point typical for `(k, y, Z, a)`, and make all names built from `V` safe. -/
theorem step (hF : CardinalInterFilter F #L) {a₀ : L} (q₀ : S.Q a₀) {A₀ : Set L} (hA₀ : A₀ ∈ F)
    {i : I} (hi : S.idx a₀ q₀ < i) :
    ∃ a, ∃ q : S.Q a, S.idx a q = i ∧ ∀ V : Set K, #V < #L →
      A₀ ∩ Bset D V a ∈ F ∧ S.cond a q (A₀ ∩ Bset D V a) ≤ S.cond a₀ q₀ A₀ ∧
        Good D (S.cond a q (A₀ ∩ Bset D V a)) a i V := by
  obtain ⟨a, q, hq, hle⟩ := S.exists_ext q₀ hA₀ i hi
  refine ⟨a, q, hq, fun V hV => ?_⟩
  have hB := Bset_mem D hF hV a
  have hAB : A₀ ∩ Bset D V a ∈ F := Filter.inter_mem hA₀ hB
  exact ⟨hAB, (S.cond_le_cond hA₀ hAB le_rfl (inter_subset_left.trans inter_subset_left)).trans hle,
    hB, q, hq, S.cond_le_cond hB hAB le_rfl (inter_subset_left.trans inter_subset_right)⟩

omit [LinearOrder K] in
theorem small_of_finite (hs : Sizes L I Γ) {V : Set K} (hV : V.Finite) : #V < #L :=
  (lt_aleph0_iff_set_finite.2 hV).trans_le hs.L0

variable {D}

/-- First case of Lemma 6.1: the colours `a^<`. The homogeneous set is `x₁ < x₂ < x₃ < y`. -/
theorem case_left (hF : CardinalInterFilter F #L) {p₀ : S.M} {o : Γ} (h4 : NoFour c p₀ o) {y : K}
    (hy : y ∈ D.Y 2) {a₀ : L} {q₀ : S.Q a₀} {A₀ : Set L} (hA₀ : A₀ ∈ F)
    (hle : S.cond a₀ q₀ A₀ ≤ p₀) {f : I → (I → Γ) × (I → Γ)}
    (hf : (aN S hs (D.al y) (D.ar y)).Val (S.cond a₀ q₀ A₀) f) {b₁ b₂ b₃ : I}
    (h0 : S.idx a₀ q₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < b₃) {n : Γ} (e12 : (f b₁).1 b₂ = n)
    (e13 : (f b₁).1 b₃ = n) (e23 : (f b₂).1 b₃ = n) : n = o := by
  have hy1 : y ∈ D.Y 1 := D.X2 (D.YX 2 hy)
  -- first point
  obtain ⟨a₁, q₁, hq₁, H₁⟩ := step D hF q₀ hA₀ h0
  obtain ⟨x₁, T₁⟩ := D.typ 1 y hy1 ∅ (empty_subset _) (notMem_empty _)
    (small_of_finite hs finite_empty) a₁
  obtain ⟨hA₁, hle₁, G₁⟩ := H₁ {x₁, y} (small_of_finite hs (by simp))
  set A₁ := A₀ ∩ Bset D {x₁, y} a₁
  set p₁ := S.cond a₁ q₁ A₁
  have E1 : (E S hs (D.ε y x₁)).Val p₁ (f b₁).1 :=
    (G₁.E_ev (by simp) (by simp) (T₁.h3 le_rfl).2.1).val (a_val (hf.mono hle₁) b₁).1
  -- second point
  obtain ⟨a₂, q₂, hq₂, H₂⟩ := step D hF q₁ hA₁ (i := b₂) (by rw [hq₁]; exact h12)
  obtain ⟨x₂, T₂⟩ := D.typ 1 y hy1 {x₁} (by simpa using T₁.mem)
    (by simpa using T₁.lt.ne') (small_of_finite hs (by simp)) a₂
  obtain ⟨hA₂, hle₂, G₂⟩ := H₂ {x₁, x₂, y} (small_of_finite hs (by simp))
  set A₂ := A₁ ∩ Bset D {x₁, x₂, y} a₂
  set p₂ := S.cond a₂ q₂ A₂
  have E2 : (E S hs (D.ε y x₂)).Val p₂ (f b₂).1 :=
    (G₂.E_ev (by simp) (by simp) (T₂.h3 le_rfl).2.1).val (a_val (hf.mono (hle₂.trans hle₁)) b₂).1
  have C12 : (c {x₁, x₂, y}).Val p₂ n := by
    have := (G₂.c_ev (t := {x₁, x₂, y}) (by simp) (T₂.h1 x₁ rfl)).val (E_val (E1.mono hle₂) b₂)
    rwa [e12] at this
  -- third point
  obtain ⟨a₃, q₃, hq₃, H₃⟩ := step D hF q₂ hA₂ (i := b₃) (by rw [hq₂]; exact h23)
  obtain ⟨x₃, T₃⟩ := D.typ 1 y hy1 {x₁, x₂}
    (by rintro z (rfl | rfl); exacts [T₁.mem, T₂.mem])
    (by rintro (h | h); exacts [T₁.lt.ne' h, T₂.lt.ne' h]) (small_of_finite hs (by simp)) a₃
  obtain ⟨hA₃, hle₃, G₃⟩ := H₃ {x₁, x₂, x₃, y} (small_of_finite hs (by simp))
  set A₃ := A₂ ∩ Bset D {x₁, x₂, x₃, y} a₃
  set p₃ := S.cond a₃ q₃ A₃
  have n12 : x₁ ≠ x₂ := fun h => T₂.pos.1 (by simp [h])
  have n13 : x₁ ≠ x₃ := fun h => T₃.pos.1 (by simp [h])
  have n23 : x₂ ≠ x₃ := fun h => T₃.pos.1 (by simp [h])
  have C13 : (c {x₁, x₃, y}).Val p₃ n := by
    have := (G₃.c_ev (t := {x₁, x₃, y}) (by simp [insert_subset_iff]) (T₃.h1 x₁ (by simp))).val
      (E_val (E1.mono (hle₃.trans hle₂)) b₃)
    rwa [e13] at this
  have C23 : (c {x₂, x₃, y}).Val p₃ n := by
    have := (G₃.c_ev (t := {x₂, x₃, y}) (by simp) (T₃.h1 x₂ (by simp))).val
      (E_val (E2.mono hle₃) b₃)
    rwa [e23] at this
  have C123 : (c {x₁, x₂, x₃}).Val p₃ n :=
    (G₃.c_eqv (t := {x₁, x₂, x₃}) (t' := {x₁, x₂, y}) (by simp [insert_subset_iff])
      (by simp [insert_subset_iff]) (T₃.h2 x₁ (by simp) x₂ (by simp) n12)).val (C12.mono hle₃)
  exact h4.apply ((hle₃.trans (hle₂.trans hle₁)).trans hle) n12 n13 T₁.lt.ne n23 T₂.lt.ne T₃.lt.ne
    C123 (C12.mono hle₃) C13 C23

/-- Second case of Lemma 6.1: the colours `a^>`. The homogeneous set is `y > y₂ > y₁ > y₀`. -/
theorem case_right (hF : CardinalInterFilter F #L) {p₀ : S.M} {o : Γ} (h4 : NoFour c p₀ o) {y : K}
    (hy : y ∈ D.Y 2) {a₀ : L} {q₀ : S.Q a₀} {A₀ : Set L} (hA₀ : A₀ ∈ F)
    (hle : S.cond a₀ q₀ A₀ ≤ p₀) {f : I → (I → Γ) × (I → Γ)}
    (hf : (aN S hs (D.al y) (D.ar y)).Val (S.cond a₀ q₀ A₀) f) {b₁ b₂ b₃ : I}
    (h0 : S.idx a₀ q₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < b₃) {n : Γ} (e12 : (f b₁).2 b₂ = n)
    (e13 : (f b₁).2 b₃ = n) (e23 : (f b₂).2 b₃ = n) : n = o := by
  have hyX2 : y ∈ D.X 2 := D.YX 2 hy
  have hyX1 : y ∈ D.X 1 := D.YX 1 (D.X2 hyX2)
  have hyX0 : y ∈ D.X 0 := D.YX 0 (D.X1 hyX1)
  -- first point
  obtain ⟨a₁, q₁, hq₁, H₁⟩ := step D hF q₀ hA₀ h0
  obtain ⟨y₂, T₂⟩ := D.typ 2 y hy ∅ (empty_subset _) (notMem_empty _)
    (small_of_finite hs finite_empty) a₁
  have hy₂1 : y₂ ∈ D.Y 1 := D.X2 T₂.mem
  have hy₂X0 : y₂ ∈ D.X 0 := D.YX 0 (D.X1 (D.YX 1 hy₂1))
  obtain ⟨hA₁, hle₁, G₁⟩ := H₁ {y₂, y} (small_of_finite hs (by simp))
  set A₁ := A₀ ∩ Bset D {y₂, y} a₁
  set p₁ := S.cond a₁ q₁ A₁
  have E1 : (E S hs (D.ε y₂ y)).Val p₁ (f b₁).2 :=
    (G₁.E_ev (by simp) (by simp) (T₂.h3 (by decide)).2.2.1).val (a_val (hf.mono hle₁) b₁).2
  have F1 : (aN S hs (D.al y₂) (D.ar y₂)).Val p₁ f :=
    (G₁.a_eqv (by simp) (by simp) (T₂.h4 rfl)).val (hf.mono hle₁)
  -- second point
  obtain ⟨a₂, q₂, hq₂, H₂⟩ := step D hF q₁ hA₁ (i := b₂) (by rw [hq₁]; exact h12)
  obtain ⟨y₁, T₁⟩ := D.typ 1 y₂ hy₂1 {y} (by simpa using hyX1)
    (by simpa using T₂.lt.ne) (small_of_finite hs (by simp)) a₂
  have hy₁0 : y₁ ∈ D.Y 0 := D.X1 T₁.mem
  obtain ⟨hA₂, hle₂, G₂⟩ := H₂ {y, y₁, y₂} (small_of_finite hs (by simp))
  set A₂ := A₁ ∩ Bset D {y, y₁, y₂} a₂
  set p₂ := S.cond a₂ q₂ A₂
  have E2 : (E S hs (D.ε y₁ y₂)).Val p₂ (f b₂).2 :=
    (G₂.E_ev (by simp) (by simp) (T₁.h3 le_rfl).2.2.1).val (a_val (F1.mono hle₂) b₂).2
  have E1' : (E S hs (D.ε y₁ y)).Val p₂ (f b₁).2 :=
    (G₂.E_eqv (by simp) (by simp) (by simp) (by simp) ((T₁.h3 le_rfl).1 y rfl).2).val
      (E1.mono hle₂)
  have C12 : (c {y, y₁, y₂}).Val p₂ n := by
    have := (G₂.c_ev (t := {y, y₁, y₂}) (by simp) (T₁.h1 y rfl)).val (E_val (E1.mono hle₂) b₂)
    rwa [e12] at this
  -- third point
  obtain ⟨a₃, q₃, hq₃, H₃⟩ := step D hF q₂ hA₂ (i := b₃) (by rw [hq₂]; exact h23)
  have hyy₁ : y₁ < y := T₁.lt.trans T₂.lt
  obtain ⟨y₀, T₀⟩ := D.typ 0 y₁ hy₁0 {y, y₂}
    (by rintro z (rfl | rfl); exacts [hyX0, hy₂X0])
    (by rintro (h | h); exacts [hyy₁.ne h, T₁.lt.ne h]) (small_of_finite hs (by simp)) a₃
  obtain ⟨hA₃, hle₃, G₃⟩ := H₃ {y, y₂, y₁, y₀} (small_of_finite hs (by simp))
  set A₃ := A₂ ∩ Bset D {y, y₂, y₁, y₀} a₃
  set p₃ := S.cond a₃ q₃ A₃
  have C13 : (c {y, y₀, y₁}).Val p₃ n := by
    have := (G₃.c_ev (t := {y, y₀, y₁}) (by simp [insert_subset_iff]) (T₀.h1 y (by simp))).val
      (E_val (E1'.mono hle₃) b₃)
    rwa [e13] at this
  have C23 : (c {y₂, y₀, y₁}).Val p₃ n := by
    have := (G₃.c_ev (t := {y₂, y₀, y₁}) (by simp [insert_subset_iff]) (T₀.h1 y₂ (by simp))).val
      (E_val (E2.mono hle₃) b₃)
    rwa [e23] at this
  have r1 : ({y, y₂, y₁} : Finset K) = {y, y₁, y₂} := by ext z; simp; tauto
  have r2 : ({y, y₁, y₀} : Finset K) = {y, y₀, y₁} := by ext z; simp; tauto
  have r3 : ({y₂, y₁, y₀} : Finset K) = {y₂, y₀, y₁} := by ext z; simp; tauto
  have C120 : (c {y, y₂, y₀}).Val p₃ n :=
    (G₃.c_eqv (t := {y, y₂, y₀}) (t' := {y, y₂, y₁}) (by simp [insert_subset_iff])
      (by simp [insert_subset_iff]) (T₀.h2 y (by simp) y₂ (by simp) T₂.lt.ne')).val
      (by rw [r1]; exact C12.mono hle₃)
  exact h4.apply ((hle₃.trans (hle₂.trans hle₁)).trans hle) T₂.lt.ne' hyy₁.ne'
    (T₀.lt.trans hyy₁).ne' T₁.lt.ne' (T₀.lt.trans T₁.lt).ne' T₀.lt.ne'
    (by rw [r1]; exact C12.mono hle₃) C120 (by rw [r2]; exact C13) (by rw [r3]; exact C23)

/-- **Lemma 6.1 of Part I of the supplement.** For some level `b` above the index of the given condition the set
`T_b = {v | a^<_b(v) = a^>_b(v) = o}` is unbounded in `chi`. -/
theorem exists_level_unbounded [WellFoundedLT I] (hF : CardinalInterFilter F #L) {p₀ : S.M} {o : Γ}
    (h4 : NoFour c p₀ o) {y : K} (hy : y ∈ D.Y 2) {a₀ : L} {q₀ : S.Q a₀} {A₀ : Set L} (hA₀ : A₀ ∈ F)
    (hle : S.cond a₀ q₀ A₀ ≤ p₀) {f : I → (I → Γ) × (I → Γ)}
    (hf : (aN S hs (D.al y) (D.ar y)).Val (S.cond a₀ q₀ A₀) f) :
    ∃ b, S.idx a₀ q₀ < b ∧ ∀ i, ∃ v, i < v ∧ (f b).1 v = o ∧ (f b).2 v = o := by
  by_contra hcon
  push Not at hcon
  choose! g hg using hcon
  have : Nonempty I := ⟨S.idx a₀ q₀⟩
  -- a sequence that grows faster than `g`
  have hstep : ∀ ξ : I, ∀ φ : Iio ξ → I, ∃ d, S.idx a₀ q₀ < d ∧ ∀ η, φ η < d ∧ g (φ η) < d := by
    intro ξ φ
    have hs1 : #(insert (S.idx a₀ q₀) (range φ ∪ range fun η => g (φ η)) : Set I) < #I := by
      refine mk_insert_le.trans_lt (add_lt_of_lt hs.I0 ((mk_union_le _ _).trans_lt
        (add_lt_of_lt hs.I0 (mk_range_le.trans_lt (hs.hIi ξ)) (mk_range_le.trans_lt (hs.hIi ξ))))
        (one_lt_aleph0.trans_le hs.I0))
    obtain ⟨d, hd⟩ := exists_gt_of_small hs.hI hs.hIi _ hs1
    exact ⟨d, hd _ (mem_insert _ _), fun η => ⟨hd _ (mem_insert_of_mem _ (Or.inl ⟨η, rfl⟩)),
      hd _ (mem_insert_of_mem _ (Or.inr ⟨η, rfl⟩))⟩⟩
  choose G hG0 hG using hstep
  obtain ⟨b, hb⟩ := exists_fix G
  have hb0 : ∀ ξ, S.idx a₀ q₀ < b ξ := fun ξ => by rw [hb]; exact hG0 _ _
  have hbl : ∀ {η ξ}, η < ξ → b η < b ξ ∧ g (b η) < b ξ := fun {η ξ} h => by
    rw [hb ξ]; exact hG ξ (fun i => b i.1) ⟨η, h⟩
  -- the Erdős–Rado theorem for pairs
  let col : Finset I → Γ × Γ := fun t =>
    if h : t.Nonempty then ((f (b (t.min' h))).1 (b (t.max' h)), (f (b (t.min' h))).2 (b (t.max' h)))
    else (o, o)
  have hcol : ∀ {η ξ : I}, η < ξ → col {η, ξ} = ((f (b η)).1 (b ξ), (f (b η)).2 (b ξ)) := by
    intro η ξ h
    have hne : ({η, ξ} : Finset I).Nonempty := ⟨η, by simp⟩
    have h1 : ({η, ξ} : Finset I).min' hne = η := by
      refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ ?_)
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exacts [le_rfl, h.le]
    have h2 : ({η, ξ} : Finset I).max' hne = ξ := by
      refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ _ (by simp))
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exacts [h.le, le_rfl]
    simp only [col, dite_eq_left hne, h1, h2]
  obtain ⟨H, hH, n, hn⟩ := erdos_rado 1 hs.hΓ0 (W := I) (C := Γ × Γ)
    (Order.succ_le_of_lt (by simpa [expn] using hs.hΓ))
    (by rw [← mul_def, mul_eq_self hs.hΓ0]) col
  have hHinf : H.Infinite := by
    rw [← Set.infinite_coe_iff, infinite_iff, hH]
    exact hs.hΓ0.trans (Order.le_succ _)
  obtain ⟨t, htH, ht3⟩ := hHinf.exists_subset_card_eq 3
  let x := t.orderEmbOfFin ht3
  have hx : ∀ j, x j ∈ H := fun j => htH (t.orderEmbOfFin_mem ht3 j)
  have hlt : ∀ {i j : Fin 3}, i < j → x i < x j := fun h => x.strictMono h
  have key : ∀ {i j : Fin 3}, i < j →
      (f (b (x i))).1 (b (x j)) = n.1 ∧ (f (b (x i))).2 (b (x j)) = n.2 := by
    intro i j h
    have := hn {x i, x j} (by simp [insert_subset_iff, hx]) (Finset.card_pair (hlt h).ne)
    rw [hcol (hlt h)] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have k01 := key (i := 0) (j := 1) (by decide)
  have k02 := key (i := 0) (j := 2) (by decide)
  have k12 := key (i := 1) (j := 2) (by decide)
  have l01 := hbl (hlt (i := 0) (j := 1) (by decide))
  have l12 := hbl (hlt (i := 1) (j := 2) (by decide))
  have e1 : n.1 = o := case_left hF h4 hy hA₀ hle hf (hb0 _) l01.1 l12.1 k01.1 k02.1 k12.1
  have e2 : n.2 = o := case_right hF h4 hy hA₀ hle hf (hb0 _) l01.1 l12.1 k01.2 k02.2 k12.2
  exact hg (b (x 0)) (hb0 _) _ l01.2 (k01.1.trans e1) (k01.2.trans e2)

end Cases

end Erdos1167
