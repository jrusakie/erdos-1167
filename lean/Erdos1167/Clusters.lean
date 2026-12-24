import Erdos1167.Levels

/-!
# Sequences of typical points, branches and clusters (compare 6.2 and 6.3 of Part I of the supplement)
-/

open Cardinal Set
universe u
namespace Erdos1167

open PName

section Seq
variable {K L I Γ : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder I] {F : Filter L}
  {S : MagidorSystem L I F} {hs : Sizes L I Γ} {c : Finset K → PName S.M Γ} (D : Data S hs c)

/-- `w` is typical for `(k, y, Z, a)`, with the data `D`. -/
abbrev Data.Typ (k : Fin 3) (y : K) (Z : Set K) (a : L) (w : K) : Prop :=
  Erdos1167.Typ S hs c D.X D.ε D.e D.al D.ar k y Z a w

/-- A sequence of points, each one typical over `Z` and the earlier ones. -/
theorem exists_typ_seq {J : Type u} [LinearOrder J] [WellFoundedLT J] (hJ : #J < #L) {k : Fin 3}
    {y : K} (hy : y ∈ D.Y k) {Z : Set K} (hZ : Z ⊆ D.X k) (hyZ : y ∉ Z) (hZs : #Z < #L) (a : L) :
    ∃ g : J → K, ∀ j, D.Typ k y (Z ∪ g '' Iio j) a (g j) := by
  classical
  obtain ⟨g, hg⟩ := exists_fix (J := J) (β := K) fun j φ =>
    if h : ∃ w, D.Typ k y (Z ∪ range φ) a w then h.choose else y
  refine ⟨g, fun j => ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hr : range (fun i : Iio j => g i.1) = g '' Iio j := by
      ext x; simp
    have hex : ∃ w, D.Typ k y (Z ∪ range (fun i : Iio j => g i.1)) a w := by
      refine D.typ k y hy _ ?_ ?_ ?_ a
      · rw [hr]
        rintro z (hz | ⟨i, hi, rfl⟩)
        exacts [hZ hz, (ih i hi).mem]
      · rw [hr]
        rintro (hz | ⟨i, hi, hiy⟩)
        exacts [hyZ hz, (ih i hi).lt.ne hiy]
      · exact (mk_union_le _ _).trans_lt (add_lt_of_lt hs.L0 hZs
          (mk_range_le.trans_lt ((mk_set_le _).trans_lt hJ)))
    have hgj : g j = hex.choose := by
      rw [hg j]; exact dite_eq_left hex
    rw [hgj, ← hr]
    exact hex.choose_spec

/-- A sequence of typical points is strictly increasing. -/
theorem typ_seq_strictMono {J : Type u} [LinearOrder J] {k : Fin 3} {y : K} {Z : Set K} {a : L}
    {g : J → K} (hg : ∀ j, D.Typ k y (Z ∪ g '' Iio j) a (g j)) : StrictMono g := by
  intro i j hij
  exact ((hg j).pos.2 (g i) (Or.inr ⟨i, hij, rfl⟩)).2 (hg i).lt

/-- A cluster at level `a` near `y`: an infinite set of points close to `y`, typical over `Z` and over
each other. -/
structure IsCluster (y : K) (Z : Set K) (a : L) (C : Set K) : Prop where
  sub : C ⊆ D.X 1
  lt : ∀ x ∈ C, x < y
  nmem : ∀ x ∈ C, x ∉ Z
  small : #C < #L
  inf : ℵ₀ ≤ #C
  large : #(Iio a) ≤ #C
  r1 : ∀ x ∈ C, ∀ z ∈ Z, S.dec hs.ΓL (c {z, x, y}) a = D.ε y z a
  r1' : ∀ x ∈ C, ∀ x' ∈ C, x < x' → S.dec hs.ΓL (c {x, x', y}) a = D.e y a
  r2 : ∀ x ∈ C, ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' →
    S.dec hs.ΓL (c {z, z', x}) a = S.dec hs.ΓL (c {z, z', y}) a
  r2' : ∀ x ∈ C, ∀ x' ∈ C, x < x' → ∀ z ∈ Z,
    S.dec hs.ΓL (c {z, x, x'}) a = S.dec hs.ΓL (c {z, x, y}) a
  r2'' : ∀ x ∈ C, ∀ x' ∈ C, ∀ x'' ∈ C, x < x' → x' < x'' →
    S.dec hs.ΓL (c {x, x', x''}) a = S.dec hs.ΓL (c {x, x', y}) a
  r3 : ∀ x ∈ C, ∀ z ∈ Z, S.dec (hs.small hs.R_le) (E S hs (D.ε z x)) a =
    S.dec (hs.small hs.R_le) (E S hs (D.ε z y)) a

theorem exists_cluster {y : K} (hy : y ∈ D.Y 1) {Z : Set K} (hZ : Z ⊆ D.X 1) (hyZ : y ∉ Z)
    (hZs : #Z < #L) (a : L) : ∃ C, IsCluster D y Z a C := by
  let θ : Cardinal.{u} := max #(Iio a) ℵ₀
  have hθ : #θ.ord.ToType = θ := mk_ord_toType θ
  have hθL : θ < #L := max_lt (hs.hLi a) hs.L1
  obtain ⟨g, hg⟩ := exists_typ_seq D (J := θ.ord.ToType) (hθ.trans_lt hθL) hy hZ hyZ hZs a
  have hmono := typ_seq_strictMono D hg
  have hcard : #(range g) = θ := (mk_range_eq g hmono.injective).trans hθ
  refine ⟨range g, ?_, ?_, ?_, hcard.trans_lt hθL, (le_max_right _ _).trans hcard.ge,
    (le_max_left _ _).trans hcard.ge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩; exact (hg j).mem
  · rintro _ ⟨j, rfl⟩; exact (hg j).lt
  · rintro _ ⟨j, rfl⟩ h; exact (hg j).pos.1 (Or.inl h)
  · rintro _ ⟨j, rfl⟩ z hz; exact (hg j).h1 z (Or.inl hz)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hij' : i < j := hmono.lt_iff_lt.1 hij
    exact ((hg j).h1 (g i) (Or.inr ⟨i, hij', rfl⟩)).trans ((hg i).h3 le_rfl).2.2.2
  · rintro _ ⟨j, rfl⟩ z hz z' hz' h; exact (hg j).h2 z (Or.inl hz) z' (Or.inl hz') h
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij z hz
    have hij' : i < j := hmono.lt_iff_lt.1 hij
    refine (hg j).h2 z (Or.inl hz) (g i) (Or.inr ⟨i, hij', rfl⟩) ?_
    rintro rfl; exact (hg i).pos.1 (Or.inl hz)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ hij hjl
    have hij' : i < j := hmono.lt_iff_lt.1 hij
    have hjl' : j < l := hmono.lt_iff_lt.1 hjl
    exact (hg l).h2 (g i) (Or.inr ⟨i, hij'.trans hjl', rfl⟩) (g j) (Or.inr ⟨j, hjl', rfl⟩) hij.ne
  · rintro _ ⟨j, rfl⟩ z hz; exact (((hg j).h3 le_rfl).1 z (Or.inl hz)).1

end Seq
end Erdos1167
