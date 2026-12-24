import Mathlib

/-!
# Definitions for the counterexample (Theorem 1 (b) of Part I of the supplement)

Everything here is a definition of ZFC combinatorics. No model of set theory is mentioned:
a colouring that lives in a forcing extension is represented by a *name* (`PName`), that is, by the
relation "`p` decides that the value is `s`".

* `L` is a well-ordered type of order type `lam`, `I` one of order type `chi`, `K` one of order type `kappa`.
-/

open Cardinal Set

universe u

namespace Erdos1167

/-! ### Names -/

/-- A name, over the forcing notion `P`, for an element of the ground-model set `S`.
`forces p s` is read "`p` decides that the value is `s`". -/
structure PName (P : Type u) [Preorder P] (S : Type u) where
  forces : P → S → Prop
  mono : ∀ {p q : P} {s : S}, q ≤ p → forces p s → forces q s
  func : ∀ {p : P} {s s' : S}, forces p s → forces p s' → s = s'
  dense : ∀ p : P, ∃ q ≤ p, ∃ s, forces q s

/-- `p ⊩ τ = s`: no extension of `p` decides a different value. -/
def PName.Val {P : Type u} [Preorder P] {S : Type u} (τ : PName P S) (p : P) (s : S) : Prop :=
  ∀ q ≤ p, ∀ s', τ.forces q s' → s' = s

/-! ### Magidor's forcing, as a list of its standard properties -/

/-- The filter `F` is closed under diagonal intersections. -/
def NormalFilter {L : Type u} [LinearOrder L] (F : Filter L) : Prop :=
  ∀ B : L → Set L, (∀ a, B a ∈ F) → {x | ∀ a < x, x ∈ B a} ∈ F

/-- The properties of Magidor's forcing `𝕄` that are used. `Q a` is the set of all lower parts with
top `a`; `cond a q A` is the condition `q ⌢ ⟨lam, A ∖ (a+1)⟩`; `idx a q` is the `i < chi` such that this
condition forces that `a` is the `i`-th point of the generic club `C = {c_i : i < chi}`.
So `p ≤ cond a q A` implies `p ⊩ a = c_i ∧ C ∖ (a+1) ⊆ A`. -/
structure MagidorSystem (L I : Type u) [LinearOrder L] [LinearOrder I] (F : Filter L) where
  M : Type u
  [instM : Preorder M]
  Q : L → Type u
  [instQ : ∀ a, Preorder (Q a)]
  card_Q : ∀ a, #(Q a) < #L
  cond : (a : L) → Q a → Set L → M
  idx : (a : L) → Q a → I
  idx_eq : ∀ {a : L} {q q' : Q a}, q' ≤ q → idx a q' = idx a q
  /-- shrinking the measure one set, and extending the lower part, gives a stronger condition -/
  cond_le_cond : ∀ {a : L} {q q' : Q a} {A A' : Set L}, A ∈ F → A' ∈ F → q' ≤ q → A' ∩ Ioi a ⊆ A →
    cond a q' A' ≤ cond a q A
  /-- conditions of the form `q ⌢ A` are dense -/
  exists_cond_le : ∀ p : M, ∃ a, ∃ q : Q a, ∃ A ∈ F, cond a q A ≤ p
  /-- `c_i` exists for every `i < chi` -/
  exists_level : ∀ (p : M) (i : I), ∃ p' ≤ p, ∃ a, ∃ q : Q a, idx a q = i ∧ p' ≤ cond a q univ
  /-- `C` is unbounded in `lam` -/
  exists_top : ∀ (p : M) (b : L), ∃ p' ≤ p, ∃ a, b < a ∧ ∃ q : Q a, p' ≤ cond a q univ
  /-- a condition with index `< i` extends to one with index `i` and the same measure one set -/
  exists_ext : ∀ {a : L} (q : Q a) {A : Set L}, A ∈ F → ∀ i, idx a q < i →
    ∃ a', ∃ q' : Q a', idx a' q' = i ∧ cond a' q' A ≤ cond a q A
  /-- `c_i` is unique -/
  top_unique : ∀ {p : M} {a a' : L} {q : Q a} {q' : Q a'} {A A' : Set L}, A ∈ F → A' ∈ F →
    p ≤ cond a q A → p ≤ cond a' q' A' → idx a q = idx a' q' → a = a'
  /-- `C` is increasing, and `C ∖ (a+1) ⊆ A` if `q ⌢ A` is in the generic filter -/
  top_lt : ∀ {p : M} {a a' : L} {q : Q a} {q' : Q a'} {A A' : Set L}, A ∈ F → A' ∈ F →
    p ≤ cond a q A → p ≤ cond a' q' A' → idx a q < idx a' q' → a < a' ∧ a' ∈ A
  inter_same : ∀ {p : M} {a : L} {q q' : Q a} {A A' : Set L}, A ∈ F → A' ∈ F →
    p ≤ cond a q A → p ≤ cond a q' A' → ∃ q'' ≤ q, q'' ≤ q' ∧ p ≤ cond a q'' (A ∩ A')
  inter_lt : ∀ {p : M} {a a' : L} {q : Q a} {q' : Q a'} {A A' : Set L}, A ∈ F → A' ∈ F → a < a' →
    p ≤ cond a q A → p ≤ cond a' q' A' → p ≤ cond a' q' (A ∩ A')
  /-- the part of the generic filter below `a` is `Q a`-generic -/
  generic : ∀ {p : M} {a : L} {q : Q a} {A : Set L}, A ∈ F → p ≤ cond a q A →
    ∀ D : Set (Q a), (∀ r ≤ q, ∃ r' ≤ r, r' ∈ D) → ∃ q' ≤ q, q' ∈ D ∧ ∃ p' ≤ p, p' ≤ cond a q' A
  /-- pure decision: on a measure one set, a name for an element of a small set is a `Q a`-name -/
  pure_decision : ∀ (S : Type u), #S < #L → ∀ (τ : PName M S) (a : L),
    ∃ T : PName (Q a) S, ∃ B ∈ F, ∀ q s, T.forces q s → τ.Val (cond a q B) s
  /-- `𝕄` adds no new functions from `chi` to a set of the ground model of size `≤ 2 ^ chi` -/
  no_new : ∀ (S : Type u), #S ≤ 2 ^ #I → ∀ (τ : I → PName M S) (p : M),
    ∃ p' ≤ p, ∃ f : I → S, ∀ i, (τ i).Val p' (f i)

attribute [instance] MagidorSystem.instM MagidorSystem.instQ

/-! ### Typical points -/

/-- `w` is not in `Z` and lies in the same position relative to `Z` as `y`. -/
def SamePos {K : Type u} [LinearOrder K] (Z : Set K) (w y : K) : Prop :=
  w ∉ Z ∧ ∀ z ∈ Z, (z < w ↔ z < y)

/-- **The principle of typical points** for `kappa` and `lam`; a statement about the model `V`.
`h` is a colouring of triples with values in small sets `A a` (`a < lam`), and `Φ`, `Ψ` are arbitrary operations on
sequences of values. `ε y z` is the value that `z` sees in `{z,w,y}` for a typical `w` close to `y`;
`al y` and `ar y` are the values of `Φ (ε y w)` and `Φ (ε w y)` for a typical `w` close to `y`. -/
def TypicalPoints (K L : Type u) [LinearOrder K] : Prop :=
  ∀ (A A' A'' : L → Type u), (∀ a, #(A a) < #L) → (∀ a, #(A' a) < #L) → (∀ a, #(A'' a) < #L) →
  ∀ (h : Finset K → ∀ a, A a) (Φ : (∀ a, A a) → ∀ a, A' a)
    (Ψ : (∀ a, A' a) → (∀ a, A' a) → ∀ a, A'' a),
  ∃ (X Y : Fin 3 → Set K) (ε : K → K → ∀ a, A a) (e : K → ∀ a, A a) (al ar : K → ∀ a, A' a),
    (Y 2).Nonempty ∧ (∀ k, Y k ⊆ X k) ∧ X 1 ⊆ Y 0 ∧ X 2 ⊆ Y 1 ∧
    ∀ k, ∀ y ∈ Y k, ∀ Z ⊆ X k, y ∉ Z → #Z < #L → ∀ a, ∃ w ∈ X k,
      w < y ∧ SamePos Z w y ∧
      (∀ z ∈ Z, h {z, w, y} a = ε y z a) ∧
      (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → h {z, z', w} a = h {z, z', y} a) ∧
      (1 ≤ k → (∀ z ∈ Z, Φ (ε z w) a = Φ (ε z y) a ∧ Φ (ε w z) a = Φ (ε y z) a) ∧
        Φ (ε y w) a = al y a ∧ Φ (ε w y) a = ar y a ∧ ε y w a = e y a) ∧
      (k = 2 → Ψ (al w) (ar w) a = Ψ (al y) (ar y) a)

/-! ### Generic systems -/

/-- The points of `X` that are limits of `X` of cofinality at least `c`. -/
def limPts {K : Type u} [LinearOrder K] (c : Cardinal.{u}) (X : Set K) : Set K :=
  {y ∈ X | ∀ Z ⊆ X ∩ Iio y, #Z < c → ∃ w ∈ X, w < y ∧ ∀ z ∈ Z, z < w}

/-- `G (u ∪ {w})` and `G (u ∪ {y})` agree below `d` for all `u ⊆ T` with at most two elements. -/
def Close {K L : Type u} [LinearOrder K] [LinearOrder L] (G : Finset K → L → Prop) (d : L)
    (T : Set K) (w y : K) : Prop :=
  ∀ v : Finset K, ↑v ⊆ T → v.card ≤ 2 → ∀ x < d, (G (insert w v) x ↔ G (insert y v) x)

/-- `G` is a mutually generic system of subsets of `lam`, indexed by the subsets of `X` with at most
three elements: near a limit point `y`, any small amount of information about the sets `G (v ∪ {w})`
(`v ⊆ Z ∪ {y}`) is realised by some `w`. -/
def IsGen {K L : Type u} [LinearOrder K] [LinearOrder L] (X : Set K) (G : Finset K → L → Prop) :
    Prop :=
  ∀ y ∈ limPts #L X, ∀ Z ⊆ X, y ∉ Z → #Z < #L → ∀ (d : L) (r : Finset K → L → Prop),
    ∃ w ∈ X, w < y ∧ SamePos Z w y ∧
      ∀ v : Finset K, ↑v ⊆ insert y Z → v.card ≤ 2 → ∀ x < d, (G (insert w v) x ↔ r v x)

/-- `F` is read continuously, and uniformly, from the system `G` on `X`. -/
def Captures {K L : Type u} [LinearOrder K] [LinearOrder L] (X : Set K) (G : Finset K → L → Prop)
    {A : L → Type u} (F : Finset K → ∀ a, A a) : Prop :=
  ∀ y ∈ X, ∀ t : Finset K, ↑t ⊆ X → y ∉ t → t.card ≤ 2 → ∀ a, ∃ d, ∀ w ∈ X,
    SamePos (t : Set K) w y → Close G d (t : Set K) w y → F (insert w t) a = F (insert y t) a

/-- `(X', G')` extends `(X, G)`: `G v` can be read off from `G' v` by an injection that depends only
on the number of elements of `v`. -/
def Extends {K L : Type u} (X' : Set K) (G' G : Finset K → L → Prop) : Prop :=
  ∃ i : ℕ → L → L, (∀ n, Function.Injective (i n)) ∧
    ∀ v : Finset K, ↑v ⊆ X' → v.card ≤ 3 → ∀ x, (G v x ↔ G' v (i v.card x))

/-- What the Cohen extension `V = V₀[g]` provides (by the theorems of `Ground.lean`, applied in `V₀`): a class of generic
systems, graded by the size of `X`, such that every function of `V` is captured after shrinking. -/
structure CohenClass (K L : Type u) [LinearOrder K] [LinearOrder L] where
  sys : ℕ → Set (Set K × (Finset K → L → Prop))
  nonempty : (sys 3).Nonempty
  gen : ∀ n, ∀ s ∈ sys n, IsGen s.1 s.2
  lim_nonempty : ∀ n, ∀ s ∈ sys n, (limPts #L s.1).Nonempty
  step : ∀ n, ∀ s ∈ sys (n + 1), ∀ F : Finset K → L → L,
    ∃ s' ∈ sys n, s'.1 ⊆ limPts #L s.1 ∧ Extends s'.1 s'.2 s.2 ∧ Captures (A := fun _ => L) s'.1 s'.2 F

/-! ### Cohen conditions and frames (used in `V₀`) -/

/-- A Cohen condition: a partial function from `B` to `Prop` with a domain of size `< c`.
Only the values of `val` on `dom` matter. -/
structure Cond (B : Type u) (c : Cardinal.{u}) where
  dom : Set B
  small : #dom < c
  val : B → Prop

instance (B : Type u) (c : Cardinal.{u}) : Preorder (Cond B c) where
  le p q := q.dom ⊆ p.dom ∧ ∀ b ∈ q.dom, (p.val b ↔ q.val b)
  le_refl p := ⟨Subset.rfl, fun _ _ => Iff.rfl⟩
  le_trans p q r hpq hqr :=
    ⟨hqr.1.trans hpq.1, fun b hb => (hpq.2 b (hqr.1 hb)).trans (hqr.2 b hb)⟩

/-- `p` decides the bit `b`, and its value is `s`. -/
def Cond.Dec {B : Type u} {c : Cardinal.{u}} (p : Cond B c) (b : B) (s : Prop) : Prop :=
  b ∈ p.dom ∧ (p.val b ↔ s)

/-- A frame on `W`: the bits `pt v x` (`v` a set of at most three elements of `W`, `x < lam`) are
pairwise different. If `g : B → Prop` is generic, then `fun v x => g (pt v x)` is a generic system. -/
def IsFrame {W L B : Type u} (pt : Finset W → L → B) : Prop :=
  ∀ v v' : Finset W, ∀ x x' : L, v.card ≤ 3 → v'.card ≤ 3 → pt v x = pt v' x' → v = v' ∧ x = x'

/-- The statement, forced by every condition, that the function named by `Fd` is captured by the
generic system `fun v x => g (pt v x)`. -/
def ForcesCaptures {W L B : Type u} [LinearOrder W] [LinearOrder L] (pt : Finset W → L → B)
    (Fd : Finset W → L → PName (Cond B #L) L) : Prop :=
  ∀ (y : W) (t : Finset W), y ∉ t → t.card ≤ 2 → ∀ (a : L) (p : Cond B #L),
    ∃ q ≤ p, ∃ d : L, ∀ w : W, SamePos (t : Set W) w y → ∀ q' ≤ q,
      (∀ v ⊆ t, ∀ x < d, ∃ s : Prop,
        q'.Dec (pt (insert w v) x) s ∧ q'.Dec (pt (insert y v) x) s) →
      ∃ q'' ≤ q', ∃ b, (Fd (insert w t) a).forces q'' b ∧ (Fd (insert y t) a).forces q'' b

/-- Iterated exponentials: `expn ν 0 = ν`, `expn ν (n+1) = 2 ^ expn ν n`. -/
def expn (ν : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => ν
  | n + 1 => 2 ^ expn ν n

/-- Every `lam`-complete proper filter on `K` extends to a `lam`-complete ultrafilter. (If this holds for all `K`, then `lam` is
strongly compact.) -/
def StronglyCompactOn (K L : Type u) : Prop :=
  ∀ G : Filter K, G.NeBot → CardinalInterFilter G #L →
    ∃ U : Ultrafilter K, (U : Filter K) ≤ G ∧ CardinalInterFilter (U : Filter K) #L

end Erdos1167
