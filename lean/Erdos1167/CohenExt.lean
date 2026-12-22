import Erdos1167.Basic

/-!
# From Theorem T1 in `V₀` to the principle `CohenClass` in `V = V₀[G]`

`G` is a generic filter on the set `Cond B #L` of the Cohen conditions. The structure `CohenExtension` lists what has to be known about `V₀[G]`;
each field is a direct consequence of a theorem that is applied in `V₀` (see the comments), of the genericity of `G`, and of the fact that `Cond B #L` is
`< lam`-closed. `CohenExtension.cohenClass` is the conclusion in `V`.
-/

open Cardinal Set
universe u
namespace Erdos1167

/-- Every set of size `< #L` below `y` is bounded below `y`. -/
def HighCof (L : Type u) {W : Type u} [LinearOrder W] (y : W) : Prop :=
  ∀ Z ⊆ Iio y, #Z < #L → ∃ w < y, ∀ z ∈ Z, z < w

/-- The generic subset of `B`. -/
def bit {B : Type u} {c : Cardinal.{u}} (G : Set (Cond B c)) (b : B) : Prop := ∃ q ∈ G, b ∈ q.dom ∧ q.val b

/-- The situation in the Cohen extension `V = V₀[G]`. The orders `W n` are in `V₀`, and `Fr n` is the set of all pairs `(f, pt)` in `V₀` such that
`f : W n ↪o K` and `pt` is a frame on `W n` (`IsFrame pt`). -/
structure CohenExtension (K L B : Type u) [LinearOrder K] [LinearOrder L] where
  W : ℕ → Type u
  [ord : ∀ n, LinearOrder (W n)]
  Fr : ∀ n, Set ((W n ↪o K) × (Finset (W n) → L → B))
  G : Set (Cond B #L)
  /-- `G` is a filter -/
  dir : ∀ {p q}, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q
  /-- small subsets of `B` are in `V₀`, and the conditions that are defined on such a set are dense -/
  small : ∀ S : Set B, #S < #L → ∃ q ∈ G, S ⊆ q.dom
  /-- the generic function gives subsets `{x | bit G (row y x)}` of `lam`, `y ∈ K`; from `ground_rows` in `V₀`: they are pairwise different -/
  row : K → L → B
  row_ne : ∀ y y', y ≠ y' → ∃ q ∈ G, ∃ (x : L) (r : Prop), q.Dec (row y x) r ∧ q.Dec (row y' x) (¬ r)
  nonempty : (Fr 3).Nonempty
  lim : ∀ n, (Fr n).Nonempty → ∃ y : W n, HighCof L y
  /-- from `forces_isGen` in `V₀`: the conditions `q` as below are dense -/
  gen : ∀ n, ∀ s ∈ Fr n, ∀ y : W n, HighCof L y → ∀ Z : Set (W n), y ∉ Z → #Z < #L →
    ∀ (d : L) (r : Finset (W n) → L → Prop), ∃ q ∈ G, ∃ w < y, SamePos Z w y ∧
      ∀ v : Finset (W n), ↑v ⊆ insert y Z → v.card ≤ 2 → ∀ x < d, q.Dec (s.2 (insert w v) x) (r v x)
  /-- from `ground_step` in `V₀`, applied to a name of `F` -/
  step : ∀ n, ∀ s ∈ Fr (n + 1), ∀ F : Finset K → L → L, ∃ s' ∈ Fr n, ∃ (i : ℕ → L → L)
    (Fd : Finset (W n) → L → PName (Cond B #L) L),
    (∀ m, Function.Injective (i m)) ∧
    (∀ ξ, ∃ η, HighCof L η ∧ s'.1 ξ = s.1 η) ∧
    (∀ (v : Finset (W n)) (u : Finset (W (n + 1))), v.card ≤ 3 → u.map s.1.toEmbedding = v.map s'.1.toEmbedding →
      ∀ x, s.2 u x = s'.2 v (i v.card x)) ∧
    (∀ t a, ∃ q ∈ G, (Fd t a).forces q (F (t.map s'.1.toEmbedding) a)) ∧
    (∀ (y : W n) (t : Finset (W n)), y ∉ t → t.card ≤ 2 → ∀ a : L, ∃ q ∈ G, ∃ d : L, ∀ w : W n, SamePos (t : Set (W n)) w y →
      ∀ q' ∈ G, q' ≤ q →
        (∀ v ⊆ t, ∀ x < d, ∃ b : Prop, q'.Dec (s'.2 (insert w v) x) b ∧ q'.Dec (s'.2 (insert y v) x) b) →
        ∃ q'' ∈ G, ∃ b, (Fd (insert w t) a).forces q'' b ∧ (Fd (insert y t) a).forces q'' b)

attribute [instance] CohenExtension.ord

namespace CohenExtension
variable {K L B : Type u} [LinearOrder K] [LinearOrder L] (E : CohenExtension K L B)

variable {E}

theorem bit_iff {q : Cond B #L} (hq : q ∈ E.G) {b : B} {s : Prop} (h : q.Dec b s) : bit E.G b ↔ s := by
  constructor
  · rintro ⟨q₁, hq₁, hb, hv⟩
    obtain ⟨r, -, h1, h2⟩ := E.dir hq hq₁
    exact h.2.1 ((h1.2 b h.1).1 ((h2.2 b hb).2 hv))
  · exact fun hs => ⟨q, hq, h.1, h.2.2 hs⟩

theorem val_unique {τ : PName (Cond B #L) L} {p q : Cond B #L} (hp : p ∈ E.G) (hq : q ∈ E.G) {a b : L}
    (h : τ.forces p a) (h' : τ.forces q b) : a = b := by
  obtain ⟨r, -, h1, h2⟩ := E.dir hp hq
  exact τ.func (τ.mono h1 h) (τ.mono h2 h')

/-- There are at least `|K|` subsets of `lam`. -/
theorem mk_le (E : CohenExtension K L B) : #K ≤ 2 ^ #L := by
  rw [← mk_set]
  refine mk_le_of_injective (f := fun y => {x | bit E.G (E.row y x)}) fun y y' h => ?_
  by_contra hne
  obtain ⟨q, hq, x, r, h1, h2⟩ := E.row_ne y y' hne
  have h3 : bit E.G (E.row y x) ↔ bit E.G (E.row y' x) := by
    have := congrArg (x ∈ ·) h
    simpa using this
  rw [bit_iff hq h1, bit_iff hq h2] at h3
  exact iff_not_self h3

/-- The preimage of a finite subset of `K`. -/
noncomputable def pull {W : Type u} [LinearOrder W] (f : W ↪o K) (v : Finset K) : Finset W := v.preimage f f.injective.injOn

theorem pull_map {W : Type u} [LinearOrder W] (f : W ↪o K) (v : Finset W) : pull f (v.map f.toEmbedding) = v := by
  ext x; simp [pull]

theorem map_pull {W : Type u} [LinearOrder W] (f : W ↪o K) {v : Finset K} (hv : (v : Set K) ⊆ range f) :
    (pull f v).map f.toEmbedding = v := by
  ext x
  simp only [pull, Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hx
    obtain ⟨w, rfl⟩ := hv hx
    exact ⟨w, hx, rfl⟩

theorem pull_insert {W : Type u} [LinearOrder W] (f : W ↪o K) (w : W) (v : Finset K) :
    pull f (insert (f w) v) = insert w (pull f v) := by
  ext x; simp [pull]

variable (E) in
/-- The system of subsets of `lam` that is given by a frame. -/
def Sys (n : ℕ) (s : (E.W n ↪o K) × (Finset (E.W n) → L → B)) : Set K × (Finset K → L → Prop) :=
  (range s.1, fun v x => bit E.G (s.2 (pull s.1 v) x))

omit [LinearOrder L] in
theorem highCof_of_limPts {W : Type u} [LinearOrder W] {f : W ↪o K} {η : W} (h : f η ∈ limPts #L (range f)) : HighCof L η := by
  intro Z hZ hc
  obtain ⟨_, ⟨w, rfl⟩, h1, h2⟩ := h.2 (f '' Z) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, f.lt_iff_lt.2 (hZ hz)⟩) (mk_image_le.trans_lt hc)
  exact ⟨w, f.lt_iff_lt.1 h1, fun z hz => f.lt_iff_lt.1 (h2 _ ⟨z, hz, rfl⟩)⟩

omit [LinearOrder L] in
theorem limPts_of_highCof {W : Type u} [LinearOrder W] {f : W ↪o K} {η : W} (h : HighCof L η) : f η ∈ limPts #L (range f) := by
  refine ⟨⟨η, rfl⟩, fun Z hZ hc => ?_⟩
  obtain ⟨w, hw, h1⟩ := h (f ⁻¹' Z) (fun z hz => f.lt_iff_lt.1 (hZ hz).2) ((mk_preimage_of_injective _ _ f.injective).trans_lt hc)
  refine ⟨f w, ⟨w, rfl⟩, f.lt_iff_lt.2 hw, fun z hz => ?_⟩
  obtain ⟨z', rfl⟩ := (hZ hz).1
  exact f.lt_iff_lt.2 (h1 z' hz)

theorem isGen {n : ℕ} {s : (E.W n ↪o K) × (Finset (E.W n) → L → B)} (hs : s ∈ E.Fr n) :
    IsGen (E.Sys n s).1 (E.Sys n s).2 := by
  intro y hy Z hZ hyZ hc d r
  obtain ⟨η, rfl⟩ := hy.1
  obtain ⟨q, hq, w, hw, h1, h2⟩ := E.gen n s hs η (highCof_of_limPts hy) (s.1 ⁻¹' Z) hyZ
    ((mk_preimage_of_injective _ _ s.1.injective).trans_lt hc) d fun v x => r (v.map s.1.toEmbedding) x
  refine ⟨s.1 w, ⟨w, rfl⟩, s.1.lt_iff_lt.2 hw, ⟨h1.1, fun z hz => ?_⟩, fun v hv hvc x hx => ?_⟩
  · obtain ⟨z', rfl⟩ := hZ hz
    rw [s.1.lt_iff_lt, s.1.lt_iff_lt]
    exact h1.2 z' hz
  · have hvr : (v : Set K) ⊆ range s.1 := hv.trans (insert_subset ⟨η, rfl⟩ hZ)
    have h3 := map_pull s.1 hvr
    have h4 := h2 (pull s.1 v) (fun z hz => by
      have : s.1 z ∈ v := by simpa [pull] using hz
      rcases hv this with h | h
      · exact Or.inl (s.1.injective h)
      · exact Or.inr h) (by rw [← h3, Finset.card_map] at hvc; exact hvc) x hx
    rw [h3] at h4
    change bit E.G (s.2 (pull s.1 (insert (s.1 w) v)) x) ↔ _
    rw [pull_insert]
    exact bit_iff hq h4

variable (E) in
/-- The generic filter decides few bits at once. -/
theorem exists_dec (S : Set B) (hS : #S < #L) (q : Cond B #L) (hq : q ∈ E.G) : ∃ q' ∈ E.G, q' ≤ q ∧ ∀ b ∈ S, q'.Dec b (bit E.G b) := by
  obtain ⟨q₁, hq₁, hS₁⟩ := E.small S hS
  obtain ⟨r, hr, h1, h2⟩ := E.dir hq hq₁
  refine ⟨r, hr, h1, fun b hb => ⟨h2.1 (hS₁ hb), fun h => ⟨r, hr, h2.1 (hS₁ hb), h⟩, fun h => ?_⟩⟩
  exact (bit_iff hr (s := r.val b) ⟨h2.1 (hS₁ hb), Iff.rfl⟩).1 h

/-- **The principle `CohenClass` holds in `V = V₀[G]`.** -/
theorem cohenClass (E : CohenExtension K L B) (hω : ℵ₀ ≤ #L) (hLi : ∀ a : L, #(Iio a) < #L) : Nonempty (CohenClass K L) := by
  refine ⟨{ sys := fun n => E.Sys n '' E.Fr n, nonempty := E.nonempty.image _, gen := ?_, lim_nonempty := ?_, step := ?_ }⟩
  · rintro n _ ⟨s, hs, rfl⟩
    exact isGen hs
  · rintro n _ ⟨s, hs, rfl⟩
    obtain ⟨y, hy⟩ := E.lim n ⟨s, hs⟩
    exact ⟨s.1 y, limPts_of_highCof hy⟩
  · rintro n _ ⟨s, hs, rfl⟩ F
    obtain ⟨s', hs', i, Fd, hi, hlim, hext, hF, hcap⟩ := E.step n s hs F
    refine ⟨_, ⟨s', hs', rfl⟩, ?_, ⟨i, hi, ?_⟩, ?_⟩
    · rintro _ ⟨ξ, rfl⟩
      obtain ⟨η, hη, h⟩ := hlim ξ
      rw [h]; exact limPts_of_highCof hη
    · intro v hv hvc x
      have h1 : (v : Set K) ⊆ range s.1 := by
        intro z hz
        obtain ⟨ξ, rfl⟩ := hv hz
        obtain ⟨η, -, h⟩ := hlim ξ
        exact ⟨η, h.symm⟩
      have h2 := map_pull s'.1 hv
      have h3 : (pull s'.1 v).card = v.card := by rw [← Finset.card_map s'.1.toEmbedding, h2]
      have h4 := hext (pull s'.1 v) (pull s.1 v) (h3.trans_le hvc) ((map_pull s.1 h1).trans h2.symm) x
      change bit E.G (s.2 (pull s.1 v) x) ↔ bit E.G (s'.2 (pull s'.1 v) (i v.card x))
      rw [h4, h3]
    · rintro _ ⟨y, rfl⟩ t ht hyt htc a
      have ht' := map_pull s'.1 ht
      have hyt' : y ∉ pull s'.1 t := fun h => hyt (by simpa [pull] using h)
      have htc' : (pull s'.1 t).card ≤ 2 := by
        rw [← Finset.card_map s'.1.toEmbedding, ht']; exact htc
      obtain ⟨q, hq, d, hd⟩ := hcap y (pull s'.1 t) hyt' htc' a
      refine ⟨d, ?_⟩
      rintro _ ⟨w, rfl⟩ hw hcl
      have hw' : SamePos ((pull s'.1 t : Finset (E.W n)) : Set (E.W n)) w y := by
        refine ⟨fun h => hw.1 (by simpa [pull] using h), fun z hz => ?_⟩
        have := hw.2 (s'.1 z) (by simpa [pull] using hz)
        rwa [s'.1.lt_iff_lt, s'.1.lt_iff_lt] at this
      -- the bits that must be decided
      let S : Set B := range fun j : ({v // v ∈ (pull s'.1 t).powerset} × Iio d) × ULift.{u} Bool =>
        s'.2 (insert (if j.2.down then w else y) j.1.1.1) j.1.2
      have hS : #S < #L := by
        refine mk_range_le.trans_lt ?_
        rw [mk_prod, mk_prod]
        simp only [lift_id]
        have hfin : ∀ (α : Type u) [Finite α], #α < #L := fun α _ => (lt_aleph0_of_finite α).trans_le hω
        exact mul_lt_of_lt hω (mul_lt_of_lt hω (hfin _) (hLi d)) (hfin _)
      obtain ⟨q', hq', hqq, hdec⟩ := E.exists_dec S hS q hq
      obtain ⟨q'', hq'', b, h1, h2⟩ := hd w hw' q' hq' hqq (fun v hv x hx => by
        have hwS := hdec (s'.2 (insert w v) x) ⟨((⟨v, Finset.mem_powerset.2 hv⟩, ⟨x, hx⟩), ⟨true⟩), rfl⟩
        have hyS := hdec (s'.2 (insert y v) x) ⟨((⟨v, Finset.mem_powerset.2 hv⟩, ⟨x, hx⟩), ⟨false⟩), rfl⟩
        refine ⟨_, hwS, hyS.1, hyS.2.trans ?_⟩
        have h := hcl (v.map s'.1.toEmbedding) (by
          intro z hz
          obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hz)
          have := hv hz'
          simpa [pull] using this) ((Finset.card_map _).trans_le ((Finset.card_le_card hv).trans htc')) x hx
        change bit E.G (s'.2 (pull s'.1 _) x) ↔ bit E.G (s'.2 (pull s'.1 _) x) at h
        rw [pull_insert, pull_insert, pull_map] at h
        exact h.symm)
      have key : ∀ z : E.W n, (Fd (insert z (pull s'.1 t)) a).forces q'' b → b = F (insert (s'.1 z) t) a := by
        intro z hz
        obtain ⟨q₁, hq₁, hf⟩ := hF (insert z (pull s'.1 t)) a
        have := val_unique hq'' hq₁ hz hf
        rw [this, Finset.map_insert, ht']
        rfl
      exact (key w h1).symm.trans (key y h2)

end CohenExtension
end Erdos1167
