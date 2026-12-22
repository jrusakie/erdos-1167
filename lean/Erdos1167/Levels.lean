import Erdos1167.Names

/-!
# T3: levels, branches and clusters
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

/-! ### The names of section 5 -/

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

end Erdos1167
