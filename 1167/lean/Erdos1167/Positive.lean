import Erdos1167.Clusters

/-!
# The homogeneous set (compare 6.4 of Part I of the supplement)
-/

open Cardinal Set
universe u
namespace Erdos1167

open PName

section Conf
variable {K L I Γ : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder I] {F : Filter L}
  {S : MagidorSystem L I F} {hs : Sizes L I Γ} {c : Finset K → PName S.M Γ} (D : Data S hs c)

/-- The set over which the cluster near `sb i` at level `ζ` is typical: all branches and all clusters
of lower levels, without `sb i` itself. -/
def Zs (sb : WithTop I → K) (CC : L → I → Set K) (i : I) (ζ : L) : Set K :=
  (range sb ∪ ⋃ ζ' : Iio ζ, ⋃ i', CC ζ' i') \ {sb i}

/-- All points that matter at level `ζ`. -/
def VV (sb : WithTop I → K) (CC : L → I → Set K) (ζ : L) : Set K :=
  range sb ∪ (⋃ ζ' : Iio ζ, ⋃ i', CC ζ' i') ∪ ⋃ i', CC ζ i'

/-- The configuration of section 6 of Part I of the supplement: branches `sb i` (`i < chi`) that split at the level `b`, the top
`sb ⊤ = y`, the clusters `CC ζ i`, the levels `v i` of the clusters, and the condition `p₃`. -/
structure Conf (o : Γ) (p₃ : S.M) where
  sb : WithTop I → K
  CC : L → I → Set K
  v : I → I
  f₁ : I → Γ
  f₂ : I → Γ
  sb_mono : StrictMono sb
  v_mono : StrictMono v
  cl : ∀ ζ, ∀ i : I, IsCluster D (sb i) (Zs sb CC i ζ) ζ (CC ζ i)
  good : ∀ r ≤ p₃, ∀ i ζ, S.Safe r ζ (v i) univ → Good D r ζ (v i) (VV sb CC ζ)
  B1 : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j → (E S hs (D.ε (sb j) (sb i))).Val p₃ f₁
  B1' : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j → (E S hs (D.ε (sb i) (sb j))).Val p₃ f₂
  B2 : ∀ i j k : WithTop I, i < j → j < k → (c {sb i, sb j, sb k}).Val p₃ o
  f₁v : ∀ i, f₁ (v i) = o
  f₂v : ∀ i, f₂ (v i) = o

variable {D} {o : Γ} {p₃ : S.M} (Q : Conf D o p₃)
namespace Conf

/-- `r ⊩ c_{v i} = ζ`. -/
def Lev (r : S.M) (i : I) (ζ : L) : Prop := S.Safe r ζ (Q.v i) univ

/-- The point `x` is seen by `r` to be the top (`j = ⊤`) or an element of the cluster on the branch `j`. -/
def At (r : S.M) (j : WithTop I) (x : K) : Prop :=
  (j = ⊤ ∧ x = Q.sb ⊤) ∨ ∃ i : I, j = i ∧ ∃ ζ, Q.Lev r i ζ ∧ x ∈ Q.CC ζ i

variable {Q} {r : S.M}

theorem sb_mem_Zs {i : I} {j : WithTop I} (h : j ≠ i) (ζ : L) : Q.sb j ∈ Zs Q.sb Q.CC i ζ :=
  ⟨Or.inl ⟨j, rfl⟩, fun h' => h (Q.sb_mono.injective h')⟩

theorem cc_mem_Zs {i j : I} {ζ ζ' : L} (hij : i < j) (hi : Q.Lev r i ζ) (hj : Q.Lev r j ζ') {x : K}
    (hx : x ∈ Q.CC ζ i) : x ∈ Zs Q.sb Q.CC j ζ' := by
  have hlt : ζ < ζ' := (hi.lt hj (Q.v_mono hij)).1
  refine ⟨Or.inr (mem_iUnion.2 ⟨⟨ζ, hlt⟩, mem_iUnion.2 ⟨i, hx⟩⟩), fun h => ?_⟩
  rw [mem_singleton_iff] at h
  refine (Q.cl ζ i).nmem x hx ?_
  rw [h]
  exact sb_mem_Zs (by simpa using hij.ne') ζ

theorem Zs_sub (i : I) (ζ : L) : Zs Q.sb Q.CC i ζ ⊆ VV Q.sb Q.CC ζ :=
  fun _ hx => Or.inl hx.1

theorem cc_sub (i : I) (ζ : L) : Q.CC ζ i ⊆ VV Q.sb Q.CC ζ :=
  fun _ hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩)

theorem sb_mem (j : WithTop I) (ζ : L) : Q.sb j ∈ VV Q.sb Q.CC ζ := Or.inl (Or.inl ⟨j, rfl⟩)

/-- Two points of one cluster and an outside point `z` which sees the colour `o` near the branch. -/
theorem two (hr : r ≤ p₃) {i : I} {ζ : L} (hl : Q.Lev r i ζ) {x x' z : K} (hx : x ∈ Q.CC ζ i)
    (hx' : x' ∈ Q.CC ζ i) (hxx : x < x') (hz : z ∈ Zs Q.sb Q.CC i ζ) {g : I → Γ}
    (hg : (E S hs (D.ε (Q.sb i) z)).Val r g) (hgv : g (Q.v i) = o) :
    (c {z, x, x'}).Val r o := by
  have G := Q.good r hr i ζ hl
  have hzV := Zs_sub i ζ hz
  have hxV := cc_sub i ζ hx
  have hxV' := cc_sub i ζ hx'
  have hsV : Q.sb i ∈ VV Q.sb Q.CC ζ := sb_mem _ ζ
  have e1 : Eqv (c {z, x, x'}) (c {z, x, Q.sb i}) r :=
    G.c_eqv (by simp [insert_subset_iff, *]) (by simp [insert_subset_iff, *])
      ((Q.cl ζ i).r2' x hx x' hx' hxx z hz)
  have e2 : Eqv (c {z, x, Q.sb i}) (S.ev (D.ε (Q.sb i) z) (Q.v i)) r :=
    G.c_ev (by simp [insert_subset_iff, *]) ((Q.cl ζ i).r1 x hx z hz)
  have := (e1.trans e2).val (E_val hg (Q.v i))
  rwa [hgv] at this

/-- Two points on the branch `i`, and the third point on a different branch or the top. -/
theorem at_two (hr : r ≤ p₃) {i : I} {ζ : L} (hl : Q.Lev r i ζ) {x x' z : K} (hx : x ∈ Q.CC ζ i)
    (hx' : x' ∈ Q.CC ζ i) (hxx : x < x') {j : WithTop I} (hj : j ≠ i) (hz : Q.At r j z) :
    (c {z, x, x'}).Val r o := by
  -- the case where `z` is a branch point above `i`
  have above : ∀ j : WithTop I, (i : WithTop I) < j → (c {Q.sb j, x, x'}).Val r o := fun j hij =>
    two hr hl hx hx' hxx (sb_mem_Zs hij.ne' ζ) ((Q.B1' i j hij).mono hr) (Q.f₂v i)
  rcases hz with ⟨rfl, rfl⟩ | ⟨i', rfl, ζ', hl', hz⟩
  · exact above ⊤ (WithTop.coe_lt_top i)
  · have hne : i' ≠ i := fun h => hj (by rw [h])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `z` lies on a lower branch
      have hzZ := cc_mem_Zs hlt hl' hl hz
      have G' := Q.good r hr i' ζ' hl'
      have e : Eqv (E S hs (D.ε (Q.sb i) z)) (E S hs (D.ε (Q.sb i) (Q.sb i'))) r :=
        G'.E_eqv (sb_mem _ ζ') (cc_sub i' ζ' hz) (sb_mem _ ζ') (sb_mem _ ζ')
          ((Q.cl ζ' i').r3 z hz _ (sb_mem_Zs (by simpa using hlt.ne') ζ'))
      exact two hr hl hx hx' hxx hzZ
        (e.val ((Q.B1 i' i (by simpa using hlt)).mono hr)) (Q.f₁v i)
    · -- `z` lies on a higher branch: replace it by the branch point
      have G' := Q.good r hr i' ζ' hl'
      have hxZ := cc_mem_Zs hgt hl hl' hx
      have hxZ' := cc_mem_Zs hgt hl hl' hx'
      have r1 : ({z, x, x'} : Finset K) = {x, x', z} := by ext w; simp; tauto
      have r2 : ({x, x', Q.sb i'} : Finset K) = {Q.sb i', x, x'} := by ext w; simp; tauto
      have e : Eqv (c {x, x', z}) (c {x, x', Q.sb i'}) r :=
        G'.c_eqv (by simp [insert_subset_iff, Zs_sub i' ζ' hxZ, Zs_sub i' ζ' hxZ', cc_sub i' ζ' hz])
          (by simp [insert_subset_iff, Zs_sub i' ζ' hxZ, Zs_sub i' ζ' hxZ', sb_mem _ ζ'])
          ((Q.cl ζ' i').r2 z hz x hxZ x' hxZ' hxx.ne)
      rw [r1]
      refine e.val ?_
      rw [r2]
      exact above i' (by simpa using hgt)

/-- Three points of one cluster. -/
theorem same {p₀ : S.M} (h4 : NoFour c p₀ o) (hp : p₃ ≤ p₀) (hr : r ≤ p₃) {i : I} {ζ : L}
    (hl : Q.Lev r i ζ) {x x' x'' : K} (hx : x ∈ Q.CC ζ i) (hx' : x' ∈ Q.CC ζ i)
    (hx'' : x'' ∈ Q.CC ζ i) (h1 : x < x') (h2 : x' < x'') : (c {x, x', x''}).Val r o := by
  have G := Q.good r hr i ζ hl
  have hsV : Q.sb i ∈ VV Q.sb Q.CC ζ := sb_mem _ ζ
  -- all triples of the cluster have the same value
  have key : ∀ {x x' x''}, x ∈ Q.CC ζ i → x' ∈ Q.CC ζ i → x'' ∈ Q.CC ζ i → x < x' → x' < x'' →
      Eqv (c {x, x', x''}) (S.ev (D.e (Q.sb i)) (Q.v i)) r := by
    intro x x' x'' hx hx' hx'' h1 h2
    have hxV := cc_sub i ζ hx
    have hxV' := cc_sub i ζ hx'
    have hxV'' := cc_sub i ζ hx''
    have e1 : Eqv (c {x, x', x''}) (c {x, x', Q.sb i}) r :=
      G.c_eqv (by simp [insert_subset_iff, *]) (by simp [insert_subset_iff, *])
        ((Q.cl ζ i).r2'' x hx x' hx' x'' hx'' h1 h2)
    exact e1.trans (G.c_ev (by simp [insert_subset_iff, *]) ((Q.cl ζ i).r1' x hx x' hx' h1))
  refine (key hx hx' hx'' h1 h2).val ?_
  intro q hq n hn
  have hinf : (Q.CC ζ i).Infinite := by
    rw [← Set.infinite_coe_iff, infinite_iff]; exact (Q.cl ζ i).inf
  obtain ⟨t, htH, ht4⟩ := hinf.exists_subset_card_eq 4
  let w := t.orderEmbOfFin ht4
  have hw : ∀ j, w j ∈ Q.CC ζ i := fun j => htH (t.orderEmbOfFin_mem ht4 j)
  have hlt : ∀ {i j : Fin 4}, i < j → w i < w j := fun h => w.strictMono h
  have val : ∀ {j₁ j₂ j₃ : Fin 4}, j₁ < j₂ → j₂ < j₃ → (c {w j₁, w j₂, w j₃}).Val q n :=
    fun a b => ((key (hw _) (hw _) (hw _) (hlt a) (hlt b)).mono hq).val (val_of_forces hn)
  exact h4.apply (hq.trans (hr.trans hp)) (hlt (i := 0) (j := 1) (by decide)).ne
    (hlt (i := 0) (j := 2) (by decide)).ne (hlt (i := 0) (j := 3) (by decide)).ne
    (hlt (i := 1) (j := 2) (by decide)).ne (hlt (i := 1) (j := 3) (by decide)).ne
    (hlt (i := 2) (j := 3) (by decide)).ne (val (by decide) (by decide)) (val (by decide) (by decide))
    (val (by decide) (by decide)) (val (by decide) (by decide))

/-- Three points on three different branches (the top counts as a branch). -/
theorem three (hr : r ≤ p₃) {i₁ i₂ : I} {j₃ : WithTop I} (h12 : i₁ < i₂) (h23 : (i₂ : WithTop I) < j₃)
    {x₁ x₂ x₃ : K} (a₁ : Q.At r i₁ x₁) (a₂ : Q.At r i₂ x₂) (a₃ : Q.At r j₃ x₃) :
    (c {x₁, x₂, x₃}).Val r o := by
  have h12' : (i₁ : WithTop I) < i₂ := by simpa using h12
  rcases a₁ with ⟨h, -⟩ | ⟨i, h, ζ₁, hl₁, hx₁⟩
  · exact absurd h (WithTop.coe_ne_top)
  obtain rfl : i₁ = i := by simpa using h
  rcases a₂ with ⟨h, -⟩ | ⟨i, h, ζ₂, hl₂, hx₂⟩
  · exact absurd h (WithTop.coe_ne_top)
  obtain rfl : i₂ = i := by simpa using h
  have G₁ := Q.good r hr i₁ ζ₁ hl₁
  have G₂ := Q.good r hr i₂ ζ₂ hl₂
  have x₁Z : x₁ ∈ Zs Q.sb Q.CC i₂ ζ₂ := cc_mem_Zs h12 hl₁ hl₂ hx₁
  have n12 : x₁ ≠ x₂ := fun h => (Q.cl ζ₂ i₂).nmem x₂ hx₂ (h ▸ x₁Z)
  have s3Z1 : Q.sb j₃ ∈ Zs Q.sb Q.CC i₁ ζ₁ := sb_mem_Zs (h12'.trans h23).ne' ζ₁
  have s3Z2 : Q.sb j₃ ∈ Zs Q.sb Q.CC i₂ ζ₂ := sb_mem_Zs h23.ne' ζ₂
  have s2Z1 : Q.sb i₂ ∈ Zs Q.sb Q.CC i₁ ζ₁ := sb_mem_Zs h12'.ne' ζ₁
  have n13 : x₁ ≠ Q.sb j₃ := fun h => (Q.cl ζ₁ i₁).nmem x₁ hx₁ (h ▸ s3Z1)
  -- replace `x₃`
  have e₃ : Eqv (c {x₁, x₂, x₃}) (c {x₁, x₂, Q.sb j₃}) r := by
    rcases a₃ with ⟨rfl, rfl⟩ | ⟨i₃, rfl, ζ₃, hl₃, hx₃⟩
    · exact fun _ _ _ => Iff.rfl
    · have h23' : i₂ < i₃ := by simpa using h23
      have G₃ := Q.good r hr i₃ ζ₃ hl₃
      have z1 := cc_mem_Zs (h12.trans h23') hl₁ hl₃ hx₁
      have z2 := cc_mem_Zs h23' hl₂ hl₃ hx₂
      exact G₃.c_eqv (by simp [insert_subset_iff, Zs_sub _ _ z1, Zs_sub _ _ z2, cc_sub i₃ ζ₃ hx₃])
        (by simp [insert_subset_iff, Zs_sub _ _ z1, Zs_sub _ _ z2, sb_mem _ ζ₃])
        ((Q.cl ζ₃ i₃).r2 x₃ hx₃ x₁ z1 x₂ z2 n12)
  -- replace `x₂`
  have e₂ : Eqv (c {x₁, x₂, Q.sb j₃}) (c {x₁, Q.sb i₂, Q.sb j₃}) r := by
    have r1 : ({x₁, x₂, Q.sb j₃} : Finset K) = {x₁, Q.sb j₃, x₂} := by ext w; simp; tauto
    have r2 : ({x₁, Q.sb i₂, Q.sb j₃} : Finset K) = {x₁, Q.sb j₃, Q.sb i₂} := by ext w; simp; tauto
    rw [r1, r2]
    exact G₂.c_eqv (by simp [insert_subset_iff, Zs_sub _ _ x₁Z, sb_mem _ ζ₂, cc_sub i₂ ζ₂ hx₂])
      (by simp [insert_subset_iff, Zs_sub _ _ x₁Z, sb_mem _ ζ₂])
      ((Q.cl ζ₂ i₂).r2 x₂ hx₂ x₁ x₁Z _ s3Z2 n13)
  -- replace `x₁`
  have e₁ : Eqv (c {x₁, Q.sb i₂, Q.sb j₃}) (c {Q.sb i₁, Q.sb i₂, Q.sb j₃}) r := by
    have r1 : ({x₁, Q.sb i₂, Q.sb j₃} : Finset K) = {Q.sb i₂, Q.sb j₃, x₁} := by ext w; simp; tauto
    have r2 : ({Q.sb i₁, Q.sb i₂, Q.sb j₃} : Finset K) = {Q.sb i₂, Q.sb j₃, Q.sb i₁} := by
      ext w; simp; tauto
    rw [r1, r2]
    exact G₁.c_eqv (by simp [insert_subset_iff, sb_mem _ ζ₁, cc_sub i₁ ζ₁ hx₁])
      (by simp [insert_subset_iff, sb_mem _ ζ₁])
      ((Q.cl ζ₁ i₁).r2 x₁ hx₁ _ s2Z1 _ s3Z1 (Q.sb_mono h23).ne)
  exact (e₃.trans (e₂.trans e₁)).val ((Q.B2 _ _ _ h12' h23).mono hr)

/-- Three different points, listed by increasing branch. -/
theorem sorted {p₀ : S.M} (h4 : NoFour c p₀ o) (hp : p₃ ≤ p₀) (hr : r ≤ p₃) {j₁ j₂ j₃ : WithTop I}
    (h12 : j₁ ≤ j₂) (h23 : j₂ ≤ j₃) {x₁ x₂ x₃ : K} (a₁ : Q.At r j₁ x₁) (a₂ : Q.At r j₂ x₂)
    (a₃ : Q.At r j₃ x₃) (n12 : x₁ ≠ x₂) (n13 : x₁ ≠ x₃) (n23 : x₂ ≠ x₃) :
    (c {x₁, x₂, x₃}).Val r o := by
  have p1 : ({x₂, x₁, x₃} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p2 : ({x₁, x₃, x₂} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p3 : ({x₃, x₁, x₂} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p4 : ({x₃, x₂, x₁} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p5 : ({x₂, x₃, x₁} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  rcases h12.eq_or_lt with rfl | h12'
  · -- `x₁`, `x₂` on the same branch
    rcases a₁ with ⟨rfl, e₁⟩ | ⟨i, rfl, ζ, hl, hx₁⟩
    · rcases a₂ with ⟨-, e₂⟩ | ⟨i, h, -⟩
      · exact absurd (e₁.trans e₂.symm) n12
      · exact absurd h WithTop.top_ne_coe
    rcases a₂ with ⟨h, -⟩ | ⟨i', h, ζ', hl', hx₂⟩
    · exact absurd h WithTop.coe_ne_top
    obtain rfl : i = i' := by simpa using h
    obtain rfl : ζ = ζ' := hl.unique hl'
    rcases h23.eq_or_lt with rfl | h23'
    · rcases a₃ with ⟨h, -⟩ | ⟨i', h, ζ', hl', hx₃⟩
      · exact absurd h WithTop.coe_ne_top
      obtain rfl : i = i' := by simpa using h
      obtain rfl : ζ = ζ' := hl.unique hl'
      rcases lt_or_gt_of_ne n12 with u | u <;> rcases lt_or_gt_of_ne n13 with v | v <;>
        rcases lt_or_gt_of_ne n23 with w | w
      · exact same h4 hp hr hl hx₁ hx₂ hx₃ u w
      · rw [← p2]; exact same h4 hp hr hl hx₁ hx₃ hx₂ v w
      · exact absurd (u.trans w) (not_lt.2 v.le)
      · rw [← p3]; exact same h4 hp hr hl hx₃ hx₁ hx₂ v u
      · rw [← p1]; exact same h4 hp hr hl hx₂ hx₁ hx₃ u v
      · exact absurd (w.trans u) (not_lt.2 v.le)
      · rw [← p5]; exact same h4 hp hr hl hx₂ hx₃ hx₁ w v
      · rw [← p4]; exact same h4 hp hr hl hx₃ hx₂ hx₁ w u
    · rcases lt_or_gt_of_ne n12 with u | u
      · rw [← p3]; exact at_two hr hl hx₁ hx₂ u h23'.ne' a₃
      · rw [← p4]; exact at_two hr hl hx₂ hx₁ u h23'.ne' a₃
  · rcases h23.eq_or_lt with rfl | h23'
    · rcases a₂ with ⟨rfl, e₁⟩ | ⟨i, rfl, ζ, hl, hx₂⟩
      · rcases a₃ with ⟨-, e₂⟩ | ⟨i, h, -⟩
        · exact absurd (e₁.trans e₂.symm) n23
        · exact absurd h WithTop.top_ne_coe
      rcases a₃ with ⟨h, -⟩ | ⟨i', h, ζ', hl', hx₃⟩
      · exact absurd h WithTop.coe_ne_top
      obtain rfl : i = i' := by simpa using h
      obtain rfl : ζ = ζ' := hl.unique hl'
      rcases lt_or_gt_of_ne n23 with u | u
      · exact at_two hr hl hx₂ hx₃ u h12'.ne a₁
      · rw [← p2]; exact at_two hr hl hx₃ hx₂ u h12'.ne a₁
    · obtain ⟨i₂, rfl⟩ := WithTop.ne_top_iff_exists.1 (h23'.trans_le le_top).ne
      obtain ⟨i₁, rfl⟩ := WithTop.ne_top_iff_exists.1 (h12'.trans_le le_top).ne
      exact three hr (by simpa using h12') h23' a₁ a₂ a₃

/-- The homogeneous set seen by `r`. -/
def H (Q : Conf D o p₃) (r : S.M) : Set K := {x | ∃ i ζ, Q.Lev r i ζ ∧ x ∈ Q.CC ζ i}

theorem homogeneous {p₀ : S.M} (h4 : NoFour c p₀ o) (hp : p₃ ≤ p₀) (hr : r ≤ p₃) {t : Finset K}
    (ht : (t : Set K) ⊆ insert (Q.sb ⊤) (Q.H r)) (ht3 : t.card = 3) : (c t).Val r o := by
  have hat : ∀ x ∈ t, ∃ j, Q.At r j x := by
    intro x hx
    rcases ht hx with h | ⟨i, ζ, hl, hx⟩
    · exact ⟨⊤, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨i, Or.inr ⟨i, rfl, ζ, hl, hx⟩⟩
  obtain ⟨x₁, x₂, x₃, n12, n13, n23, rfl⟩ := Finset.card_eq_three.1 ht3
  obtain ⟨j₁, a₁⟩ := hat x₁ (by simp)
  obtain ⟨j₂, a₂⟩ := hat x₂ (by simp)
  obtain ⟨j₃, a₃⟩ := hat x₃ (by simp)
  have p1 : ({x₂, x₁, x₃} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p2 : ({x₁, x₃, x₂} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p3 : ({x₃, x₁, x₂} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p4 : ({x₃, x₂, x₁} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  have p5 : ({x₂, x₃, x₁} : Finset K) = {x₁, x₂, x₃} := by ext w; simp; tauto
  rcases le_total j₁ j₂ with u | u <;> rcases le_total j₁ j₃ with v | v <;>
    rcases le_total j₂ j₃ with w | w
  · exact sorted h4 hp hr u w a₁ a₂ a₃ n12 n13 n23
  · rw [← p2]; exact sorted h4 hp hr v w a₁ a₃ a₂ n13 n12 n23.symm
  · exact sorted h4 hp hr u w a₁ a₂ a₃ n12 n13 n23
  · rw [← p3]; exact sorted h4 hp hr v u a₃ a₁ a₂ n13.symm n23.symm n12
  · rw [← p1]; exact sorted h4 hp hr u v a₂ a₁ a₃ n12.symm n23 n13
  · rw [← p4]; exact sorted h4 hp hr w u a₃ a₂ a₁ n23.symm n13.symm n12.symm
  · rw [← p5]; exact sorted h4 hp hr w v a₂ a₃ a₁ n23 n12.symm n13.symm
  · rw [← p4]; exact sorted h4 hp hr w u a₃ a₂ a₁ n23.symm n13.symm n12.symm

end Conf

/-! ### Construction of the configuration -/

omit [LinearOrder K] in
theorem card_iUnion_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) {ι : Type u} (hι : #ι < κ)
    {f : ι → Set K} (hf : ∀ i, #(f i) < κ) : #(⋃ i, f i : Set K) < κ :=
  (mk_iUnion_le_sum_mk).trans_lt (sum_lt_of_isRegular hκ hι hf)

/-- The branches, all splitting at the level `b`, and the condition that decides everything about
them. -/
structure Branches (D : Data S hs c) (o : Γ) (p₀ : S.M) (y : K) where
  sb : WithTop I → K
  b : I
  a : L
  q : S.Q a
  A : Set L
  f₁ : I → Γ
  f₂ : I → Γ
  hA : A ∈ F
  hq : S.idx a q = b
  hle : S.cond a q A ≤ p₀
  sb_top : sb ⊤ = y
  sb_mono : StrictMono sb
  sbX : ∀ j, sb j ∈ D.X 2
  B1 : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j →
    (E S hs (D.ε (sb j) (sb i))).Val (S.cond a q A) f₁
  B1' : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j →
    (E S hs (D.ε (sb i) (sb j))).Val (S.cond a q A) f₂
  B2 : ∀ i j k : WithTop I, i < j → j < k → (c {sb i, sb j, sb k}).Val (S.cond a q A) o
  hT : ∀ i, ∃ v, i < v ∧ f₁ v = o ∧ f₂ v = o

theorem exists_branches [WellFoundedLT I] (hF : CardinalInterFilter F #L) {p₀ : S.M}
    (h4 : NoFour c p₀ o) {y : K} (hy : y ∈ D.Y 2) : Nonempty (Branches D o p₀ y) := by
  obtain ⟨p, hp, f, hf⟩ := (aN S hs (D.al y) (D.ar y)).exists_val p₀
  obtain ⟨a₀, q₀, A₀, hA₀, hle₀⟩ := S.exists_cond_le p
  have hf₀ := hf.mono hle₀
  obtain ⟨b, hb0, hbT⟩ := exists_level_unbounded hF h4 hy hA₀ (hle₀.trans hp) hf₀
  obtain ⟨a, q, hq, H⟩ := step D hF q₀ hA₀ hb0
  obtain ⟨s, T⟩ := exists_typ_seq D (J := I) hs.hIL hy (empty_subset _) (notMem_empty _)
    (small_of_finite hs finite_empty) a
  have smono : StrictMono s := typ_seq_strictMono D T
  have mem : ∀ {i j : I}, i < j → s i ∈ (∅ ∪ s '' Iio j : Set K) := fun h => Or.inr ⟨_, h, rfl⟩
  let sb : WithTop I → K := fun j => WithTop.recTopCoe y s j
  have sb_mono : StrictMono sb := by
    intro i j hij
    induction i using WithTop.recTopCoe with
    | top => exact absurd hij (not_lt.2 le_top)
    | coe i =>
      induction j using WithTop.recTopCoe with
      | top => exact (T i).lt
      | coe j => exact smono (by simpa using hij)
  have sbX : ∀ j, sb j ∈ D.X 2 := by
    intro j
    induction j using WithTop.recTopCoe with
    | top => exact D.YX 2 hy
    | coe j => exact (T j).mem
  have hsm : #(range sb) < #L := by
    refine mk_range_le.trans_lt ?_
    have : #(WithTop I) = #I + 1 := mk_option
    rw [this]
    exact add_lt_of_lt hs.L0 hs.hIL (one_lt_aleph0.trans_le hs.L0)
  obtain ⟨hA, hle, G⟩ := H (range sb) hsm
  have hV : ∀ j, sb j ∈ range sb := fun j => ⟨j, rfl⟩
  have hfa := a_val (hf₀.mono hle) b
  have dE1 : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j →
      S.dec (hs.small hs.R_le) (E S hs (D.ε (sb j) (sb i))) a = D.al y a := by
    intro i j hij
    induction j using WithTop.recTopCoe with
    | top => exact ((T i).h3 (by decide)).2.1
    | coe j =>
      exact (((T j).h3 (by decide)).1 (s i) (mem (by simpa using hij))).2.trans
        ((T i).h3 (by decide)).2.1
  have dE2 : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j →
      S.dec (hs.small hs.R_le) (E S hs (D.ε (sb i) (sb j))) a = D.ar y a := by
    intro i j hij
    induction j using WithTop.recTopCoe with
    | top => exact ((T i).h3 (by decide)).2.2.1
    | coe j =>
      exact (((T j).h3 (by decide)).1 (s i) (mem (by simpa using hij))).1.trans
        ((T i).h3 (by decide)).2.2.1
  have B1 : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j →
      (E S hs (D.ε (sb j) (sb i))).Val (S.cond a q (A₀ ∩ Bset D (range sb) a)) (f b).1 :=
    fun i j hij => (G.E_ev (hV j) (hV i) (dE1 i j hij)).val hfa.1
  have B1' : ∀ i : I, ∀ j : WithTop I, (i : WithTop I) < j →
      (E S hs (D.ε (sb i) (sb j))).Val (S.cond a q (A₀ ∩ Bset D (range sb) a)) (f b).2 :=
    fun i j hij => (G.E_ev (hV i) (hV j) (dE2 i j hij)).val hfa.2
  have sub3 : ∀ i j k, ((({sb i, sb j, sb k} : Finset K)) : Set K) ⊆ range sb := by
    intro i j k; simp [insert_subset_iff]
  have C : ∀ i j k : WithTop I, i < j → j < k →
      (c {sb i, sb j, sb k}).Val (S.cond a q (A₀ ∩ Bset D (range sb) a)) ((f b).1 b) := by
    intro i j k hij hjk
    obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.1 (hjk.trans_le le_top).ne
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.1 (hij.trans_le le_top).ne
    have hij' : i < j := by simpa using hij
    have h1 : (c {sb i, sb j, sb ⊤}).Val (S.cond a q (A₀ ∩ Bset D (range sb) a)) ((f b).1 b) :=
      (G.c_ev (sub3 i j ⊤) ((T j).h1 (s i) (mem hij'))).val
        (E_val (B1 i ⊤ (WithTop.coe_lt_top i)) b)
    induction k using WithTop.recTopCoe with
    | top => exact h1
    | coe k =>
      have hjk' : j < k := by simpa using hjk
      exact (G.c_eqv (sub3 i j k) (sub3 i j ⊤)
        ((T k).h2 (s i) (mem (hij'.trans hjk')) (s j) (mem hjk') (smono hij').ne)).val h1
  have hp₂ : S.cond a q (A₀ ∩ Bset D (range sb) a) ≤ p₀ := hle.trans (hle₀.trans hp)
  have ho : (f b).1 b = o := by
    obtain ⟨i₁, h1, -⟩ := hbT b
    obtain ⟨i₂, h2, -⟩ := hbT i₁
    have l1 : (b : WithTop I) < i₁ := by simpa using h1
    have l2 : (i₁ : WithTop I) < i₂ := by simpa using h2
    have l3 : (i₂ : WithTop I) < ⊤ := WithTop.coe_lt_top _
    exact h4.apply hp₂ (sb_mono l1).ne (sb_mono (l1.trans l2)).ne (sb_mono (l1.trans (l2.trans l3))).ne
      (sb_mono l2).ne (sb_mono (l2.trans l3)).ne (sb_mono l3).ne (C _ _ _ l1 l2)
      (C _ _ _ l1 (l2.trans l3)) (C _ _ _ (l1.trans l2) l3) (C _ _ _ l2 l3)
  exact ⟨⟨sb, b, a, q, _, (f b).1, (f b).2, hA, hq, hp₂, rfl, sb_mono, sbX, B1, B1',
    fun i j k h1 h2 => ho ▸ C i j k h1 h2, hbT⟩⟩

theorem exists_conf [WellFoundedLT I] [WellFoundedLT L] (hF : CardinalInterFilter F #L)
    (hFn : NormalFilter F) {p₀ : S.M} {y : K} (R : Branches D o p₀ y) :
    ∃ p₃ ≤ p₀, ∃ Q : Conf D o p₃, Q.sb ⊤ = y := by
  classical
  have sbX1 : ∀ j, R.sb j ∈ D.X 1 := fun j => D.YX 1 (D.X2 (R.sbX j))
  have hsm : #(range R.sb) < #L := by
    refine mk_range_le.trans_lt ?_
    have : #(WithTop I) = #I + 1 := mk_option
    rw [this]
    exact add_lt_of_lt hs.L0 hs.hIL (one_lt_aleph0.trans_le hs.L0)
  -- the clusters
  obtain ⟨CC, hCC⟩ := exists_fix (J := L) (β := I → Set K) fun ζ φ i =>
    if h : ∃ C, IsCluster D (R.sb i) ((range R.sb ∪ ⋃ ζ' : Iio ζ, ⋃ i', φ ζ' i') \ {R.sb i}) ζ C
      then h.choose else ∅
  have cl : ∀ ζ, ∀ i : I, IsCluster D (R.sb i) (Zs R.sb CC i ζ) ζ (CC ζ i) := by
    intro ζ
    induction ζ using WellFoundedLT.induction with
    | ind ζ ih =>
      intro i
      have hex : ∃ C, IsCluster D (R.sb i) (Zs R.sb CC i ζ) ζ C := by
        refine exists_cluster D (D.X2 (R.sbX i)) ?_ (fun h => h.2 rfl) ?_ ζ
        · rintro x ⟨⟨j, rfl⟩ | hx, -⟩
          · exact sbX1 j
          · obtain ⟨ζ', hx⟩ := mem_iUnion.1 hx
            obtain ⟨i', hx⟩ := mem_iUnion.1 hx
            exact (ih ζ'.1 ζ'.2 i').sub hx
        · refine (mk_le_mk_of_subset sdiff_subset).trans_lt ((mk_union_le _ _).trans_lt
            (add_lt_of_lt hs.L0 hsm (card_iUnion_lt hs.hL (hs.hLi ζ) fun ζ' =>
              card_iUnion_lt hs.hL hs.hIL fun i' => (ih ζ'.1 ζ'.2 i').small)))
      have : CC ζ i = hex.choose := by
        rw [hCC ζ]; exact dite_eq_left hex
      rw [this]; exact hex.choose_spec
  have hVV : ∀ ζ, #(VV R.sb CC ζ) < #L := fun ζ =>
    (mk_union_le _ _).trans_lt (add_lt_of_lt hs.L0 ((mk_union_le _ _).trans_lt
      (add_lt_of_lt hs.L0 hsm (card_iUnion_lt hs.hL (hs.hLi ζ) fun ζ' =>
        card_iUnion_lt hs.hL hs.hIL fun i' => (cl ζ'.1 i').small)))
      (card_iUnion_lt hs.hL hs.hIL fun i' => (cl ζ i').small))
  -- the diagonal intersection
  let BB : Set L := {ξ | ∀ ζ < ξ, ξ ∈ Bset D (VV R.sb CC ζ) ζ}
  have hBB : BB ∈ F := hFn _ fun ζ => Bset_mem D hF (hVV ζ) ζ
  have hAB : R.A ∩ BB ∈ F := Filter.inter_mem R.hA hBB
  have hle : S.cond R.a R.q (R.A ∩ BB) ≤ S.cond R.a R.q R.A :=
    S.cond_le_cond R.hA hAB le_rfl (inter_subset_left.trans inter_subset_left)
  -- the levels of the clusters
  have hstep : ∀ i : I, ∀ φ : Iio i → I, ∃ v, R.b < v ∧ (∀ η, φ η < v) ∧ R.f₁ v = o ∧ R.f₂ v = o := by
    intro i φ
    have : Nonempty I := ⟨i⟩
    obtain ⟨d, hd⟩ := exists_gt_of_small hs.hI hs.hIi (insert R.b (range φ))
      (mk_insert_le.trans_lt (add_lt_of_lt hs.I0 (mk_range_le.trans_lt (hs.hIi i))
        (one_lt_aleph0.trans_le hs.I0)))
    obtain ⟨v, hdv, h1, h2⟩ := R.hT d
    exact ⟨v, (hd _ (mem_insert _ _)).trans hdv,
      fun η => (hd _ (mem_insert_of_mem _ ⟨η, rfl⟩)).trans hdv, h1, h2⟩
  choose g g0 g1 g2 g3 using hstep
  obtain ⟨v, hv⟩ := exists_fix g
  have v_mono : StrictMono v := fun i j hij => by
    rw [hv j]; exact g1 j (fun i => v i.1) ⟨i, hij⟩
  refine ⟨S.cond R.a R.q (R.A ∩ BB), hle.trans R.hle,
    ⟨R.sb, CC, v, R.f₁, R.f₂, R.sb_mono, v_mono, cl, ?_, fun i j h => (R.B1 i j h).mono hle,
      fun i j h => (R.B1' i j h).mono hle, fun i j k h h' => (R.B2 i j k h h').mono hle,
      fun i => by rw [hv i]; exact g2 _ _, fun i => by rw [hv i]; exact g3 _ _⟩, R.sb_top⟩
  intro r hr i ζ hl
  have h0 : S.Safe r R.a R.b (R.A ∩ BB) := ⟨hAB, R.q, R.hq, hr⟩
  have hbv : R.b < v i := by rw [hv i]; exact g0 _ _
  exact (h0.inter hl hbv).weaken (Bset_mem D hF (hVV ζ) ζ) fun ξ hξ => hξ.1.1.2 ζ hξ.2

end Conf

/-- **The positive relation.** In `V`: typical points give the positive relation in the extension by `𝕄`. -/
theorem positive_relation {K L I Γ : Type u} [LinearOrder K] [WellFoundedLT K]
    [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I]
    (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (hI : (#I).IsRegular) (hIi : ∀ i : I, #(Iio i) < #I) (hIL : #I < #L)
    (hΓ : 2 ^ #Γ < #I) (hΓ0 : ℵ₀ ≤ #Γ)
    (F : Filter L) (hFc : CardinalInterFilter F #L) (hFn : NormalFilter F)
    (S : MagidorSystem L I F) (hTP : TypicalPoints K L)
    (o : Γ) (c : Finset K → PName S.M Γ) (p₀ : S.M) :
    (∃ p ≤ p₀, ∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧
      ∀ t ⊆ s, t.card = 3 → (c t).Val p n) ∨
    (∃ p ≤ p₀, ∃ (y : K) (H : S.M → Set K),
      (∀ q r, r ≤ q → H q ⊆ H r) ∧
      (∀ q, ∀ x ∈ H q, x < y) ∧
      (∀ q ≤ p, ∀ t : Finset K, ↑t ⊆ insert y (H q) → t.card = 3 → (c t).Val q o) ∧
      (∀ q ≤ p, ∀ b : L, ∃ r ≤ q, #(Iio b) ≤ #(H r))) := by
  by_cases h : ∃ p ≤ p₀, ∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧
      ∀ t ⊆ s, t.card = 3 → (c t).Val p n
  · exact Or.inl h
  right
  have h4 : NoFour c p₀ o := fun p hp n s hs ht => by
    by_contra hn
    exact h ⟨p, hp, n, hn, s, hs, ht⟩
  let hs : Sizes L I Γ := ⟨hL, hLi, hLs, hI, hIi, hIL, hΓ, hΓ0⟩
  obtain ⟨D⟩ := exists_data S hs hTP c
  obtain ⟨y, hy⟩ := D.ne
  obtain ⟨R⟩ := exists_branches hFc h4 hy
  obtain ⟨p₃, hp₃, Q, hQy⟩ := exists_conf hFc hFn R
  refine ⟨p₃, hp₃, y, Q.H, ?_, ?_, ?_, ?_⟩
  · rintro q r hr x ⟨i, ζ, hl, hx⟩
    exact ⟨i, ζ, hl.mono hr, hx⟩
  · rintro q x ⟨i, ζ, hl, hx⟩
    rw [← hQy]
    exact ((Q.cl ζ i).lt x hx).trans (Q.sb_mono (WithTop.coe_lt_top i))
  · intro q hq t ht ht3
    exact Conf.homogeneous h4 hp₃ hq (by rwa [hQy]) ht3
  · intro q hq b
    obtain ⟨r₁, hr₁, a', hba, q', hle'⟩ := S.exists_top q b
    have : Nonempty I := ⟨S.idx a' q'⟩
    obtain ⟨i, hi⟩ := exists_gt_of_small hs.hI hs.hIi {S.idx a' q'} (by
      rw [mk_singleton]; exact one_lt_aleph0.trans_le hs.I0)
    have hiv : S.idx a' q' < Q.v i := (hi _ rfl).trans_le Q.v_mono.le_apply
    obtain ⟨r, hr, ζ, hl⟩ := S.exists_safe r₁ (Q.v i)
    have hlt : a' < ζ :=
      (MagidorSystem.Safe.lt ⟨Filter.univ_mem, q', rfl, hr.trans hle'⟩ hl hiv).1
    refine ⟨r, hr.trans hr₁, ?_⟩
    calc #(Iio b) ≤ #(Iio ζ) := mk_le_mk_of_subset (Iio_subset_Iio (hba.trans hlt).le)
      _ ≤ #(Q.CC ζ i) := (Q.cl ζ i).large
      _ ≤ #(Q.H r) := mk_le_mk_of_subset fun x hx => ⟨i, ζ, hl, hx⟩

end Erdos1167
