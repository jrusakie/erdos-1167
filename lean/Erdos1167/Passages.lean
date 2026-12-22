import Erdos1167.TheoremA

/-!
# The two passages between models, checked in an abstract form

Sections 4.4 and 5.3 of `proof.md` show that `CohenExtension` and `MagidorExtension` exist in the extensions. This file checks that nothing is missing in these arguments:
each field is derived from an explicit list of facts about the extension. The type theory plays the role of the larger model, and "belongs to the smaller model" is an
abstract predicate, about which only the listed facts are assumed. That these facts are true is what sections 4 and 5 of `proof.md` say; it is not proved here.
This file is not used in the other files.
-/

open Cardinal Set
universe u
namespace Erdos1167
namespace Passages

/-- If `τ.Val p s`, then the conditions that force `s` are dense below `p`. -/
theorem dense_of_val {P S : Type u} [Preorder P] {τ : PName P S} {p : P} {s : S} (h : τ.Val p s) :
    ∀ q ≤ p, ∃ r ≤ q, r ∈ {q | τ.forces q s} := by
  intro q hq
  obtain ⟨r, hr, s', hs⟩ := τ.dense q
  exact ⟨r, hr, h r (hr.trans hq) s' hs ▸ hs⟩

/-! ### From `V` to `W` -/

section VtoW
variable {K L I Γ P : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder I] [Preorder P]

/-- `Forces c o p`, evaluated in `V`: `H` belongs to `V`, and `leV b A` means `|b| ≤ |A|` in `V`. -/
def ForcesV (InH : (P → Set K) → Prop) (leV : L → Set K → Prop) (c : Finset K → PName P Γ) (o : Γ) (p : P) : Prop :=
  (∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧ ∀ t ⊆ s, t.card = 3 → (c t).Val p n) ∨
  (∃ (y : K) (H : P → Set K), InH H ∧ (∀ q r, r ≤ q → H q ⊆ H r) ∧ (∀ q, ∀ x ∈ H q, x < y) ∧
    (∀ q ≤ p, ∀ t : Finset K, ↑t ⊆ insert y (H q) → t.card = 3 → (c t).Val q o) ∧
    (∀ q ≤ p, ∀ b : L, ∃ r ≤ q, leV b (H r)))

/-- The condition `r` forces that some `s < d` is not a value of the function with the names `τ j`. -/
def Misses {b d : L} (τ : Iio b → PName P (Iio d)) (r : P) : Prop := ∃ s : Iio d, ∀ j, ∀ r' ≤ r, ¬ (τ j).forces r' s

/-- Section 5.3 of `proof.md`. `InD`, `InN`, `InT`, `InH` mean "belongs to `V`", for sets of conditions, for functions from finite sets to names, for sequences of names, and
for functions from conditions to subsets of `K`. -/
theorem exists_magidorExtension
    -- `G` is a generic filter: fact (3) of `proof.md`
    (G : Set P) (hG : ∀ {p q}, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q) (hne : G.Nonempty)
    (InD : Set P → Prop) (h3 : ∀ D, InD D → ∀ p ∈ G, (∀ q ≤ p, ∃ r ≤ q, r ∈ D) → ∃ q ∈ G, q ∈ D)
    -- functions of `W` have names in `V`: fact (2)
    (InN : (Finset K → PName P Γ) → Prop) (h2 : ∀ F : Finset K → Γ, ∃ c, InN c ∧ ∀ t, ∃ q ∈ G, (c t).forces q (F t))
    (InT : ∀ {b d : L}, (Iio b → PName P (Iio d)) → Prop)
    (h2' : ∀ {b d : L} (f : Iio b → Iio d), ∃ τ, InT τ ∧ ∀ j, ∃ q ∈ G, (τ j).forces q (f j))
    -- injections of `V` belong to `W`
    (InH : (P → Set K) → Prop) (leV : L → Set K → Prop) (habs : ∀ b A, leV b A → #(Iio b) ≤ #A)
    -- `theorem_V`, `exists_club` and `limit_cardinal`, applied in `V`
    (hV : ∀ o c, InN c → ∀ p₀, ∃ p ≤ p₀, ForcesV InH leV c o p)
    (pt : P → L → I → Prop) (c1 : ∀ p p' a i, p' ≤ p → pt p a i → pt p' a i)
    (c2 : ∀ p a a' i i', pt p a i → pt p a' i' → (a < a' ↔ i < i'))
    (c3 : ∀ p i, ∃ p' ≤ p, ∃ a, pt p' a i) (c4 : ∀ p b, ∃ p' ≤ p, ∃ a i, pt p' a i ∧ b < a)
    (hlim : ∀ b p, ∃ p' ≤ p, ∃ d : L, Nonempty (Iio d) ∧ ∀ τ : Iio b → PName P (Iio d), InT τ → ∀ q ≤ p', ∃ r ≤ q, Misses τ r)
    -- sets that are defined in `V` belong to `V`
    (d1 : ∀ c, InN c → ∀ t n, InD {q | (c t).forces q n}) (d2 : ∀ c, InN c → ∀ o, InD {p | ForcesV InH leV c o p})
    (d3 : ∀ H, InH H → ∀ b, InD {r | leV b (H r)}) (d4 : ∀ i, InD {p | ∃ a, pt p a i}) (d5 : ∀ b, InD {p | ∃ a i, pt p a i ∧ b < a})
    (d6 : ∀ b, InD {p' | ∃ d : L, Nonempty (Iio d) ∧ ∀ τ : Iio b → PName P (Iio d), InT τ → ∀ q ≤ p', ∃ r ≤ q, Misses τ r})
    (d7 : ∀ {b d : L} (τ : Iio b → PName P (Iio d)), InT τ → InD {r | Misses τ r}) :
    ∃ E : MagidorExtension K L I Γ P, E.G = G := by
  obtain ⟨g, hg⟩ := hne
  refine ⟨{ G := G, dir := hG, club := fun a i => ∃ p ∈ G, pt p a i, club_lt := ?_, club_onto := ?_, club_unbounded := ?_, lim := ?_, eval := ?_ }, rfl⟩
  · rintro a a' i i' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    obtain ⟨r, -, h1, h2⟩ := hG hp hp'
    exact c2 r a a' i i' (c1 _ _ _ _ h1 h) (c1 _ _ _ _ h2 h')
  · intro i
    obtain ⟨q, hq, a, ha⟩ := h3 _ (d4 i) g hg fun q _ => c3 q i
    exact ⟨a, q, hq, ha⟩
  · intro b
    obtain ⟨q, hq, a, i, ha, hb⟩ := h3 _ (d5 b) g hg fun q _ => c4 q b
    exact ⟨a, i, ⟨q, hq, ha⟩, hb⟩
  · intro b
    obtain ⟨p', hp', d, hdne, hd⟩ := h3 _ (d6 b) g hg fun q _ => hlim b q
    refine ⟨d, not_le.1 fun hle => ?_⟩
    obtain ⟨e⟩ : Nonempty (Iio d ↪ Iio b) := hle
    obtain ⟨τ, hτ, hτf⟩ := h2' (Function.invFun e)
    obtain ⟨r, hr, s, hs⟩ := h3 _ (d7 τ hτ) p' hp' (hd τ hτ)
    obtain ⟨j, rfl⟩ := Function.invFun_surjective e.injective s
    obtain ⟨q, hq, hqs⟩ := hτf j
    obtain ⟨r', -, h1, h2⟩ := hG hr hq
    exact hs j r' h1 ((τ j).mono h2 hqs)
  · intro F o
    obtain ⟨c, hc, hcF⟩ := h2 F
    refine ⟨c, hcF, ?_⟩
    obtain ⟨p, hp, h⟩ := h3 _ (d2 c hc o) g hg fun q _ => hV o c hc q
    rcases h with ⟨n, hn, s, hs, h⟩ | ⟨y, H, hH, a1, a2, a3, a4⟩
    · exact Or.inl ⟨n, hn, s, hs, fun t ht htc => h3 _ (d1 c hc t n) p hp (dense_of_val (h t ht htc))⟩
    · refine Or.inr ⟨p, hp, y, H, a1, a2, fun q hq hqp t ht htc => h3 _ (d1 c hc t o) q hq (dense_of_val (a3 q hqp t ht htc)), fun b => ?_⟩
      obtain ⟨r, hr, h⟩ := h3 _ (d3 H hH b) p hp fun q hq => a4 q hq b
      exact ⟨r, hr, habs _ _ h⟩

end VtoW

/-! ### From `V₀` to `V` -/

section V0toV
variable {K L B : Type u} [LinearOrder K] [LinearOrder L]

/-- Section 4.2 of `proof.md`: a name over the set `P₀` of the conditions of `V₀` becomes a name over all conditions, if each condition is equivalent to one in `P₀`. -/
def lift {P S : Type u} [Preorder P] (P₀ : Set P) (hP : ∀ p, ∃ p₀ ∈ P₀, p ≤ p₀ ∧ p₀ ≤ p) (τ : PName P₀ S) : PName P S where
  forces p s := ∃ p₀ : P₀, p ≤ p₀.1 ∧ τ.forces p₀ s
  mono := fun hq ⟨p₀, h, h'⟩ => ⟨p₀, hq.trans h, h'⟩
  func := by
    rintro p s s' ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    obtain ⟨p₁, hp₁, h1, h2⟩ := hP p
    exact τ.func (p := ⟨p₁, hp₁⟩) (τ.mono (show (⟨p₁, hp₁⟩ : P₀) ≤ a from h2.trans ha) h) (τ.mono (show (⟨p₁, hp₁⟩ : P₀) ≤ b from h2.trans hb) h')
  dense := fun p => by
    obtain ⟨p₁, hp₁, -, h2⟩ := hP p
    obtain ⟨q, hq, s, hs⟩ := τ.dense ⟨p₁, hp₁⟩
    exact ⟨q.1, (show q.1 ≤ p₁ from hq).trans h2, s, q, le_rfl, hs⟩

/-- Property (4) in section 4.4 of `proof.md`, for the conditions `q` in `P₀`. -/
def Captured {W : Type u} [LinearOrder W] {P₀ : Set (Cond B #L)} (pt : Finset W → L → B) (Fd : Finset W → L → PName P₀ L) (y : W) (t : Finset W) (a : L)
    (q : P₀) : Prop :=
  ∃ d : L, ∀ w : W, SamePos (t : Set W) w y → ∀ q' ≤ q, (∀ v ⊆ t, ∀ x < d, ∃ s : Prop, q'.1.Dec (pt (insert w v) x) s ∧ q'.1.Dec (pt (insert y v) x) s) →
    ∃ q'' ≤ q', ∃ b, (Fd (insert w t) a).forces q'' b ∧ (Fd (insert y t) a).forces q'' b

/-- Section 4.4 of `proof.md`. `P₀` is the set of the conditions that belong to `V₀`; `InD`, `InN` mean "belongs to `V₀`", for sets of conditions and for functions to names. -/
theorem exists_cohenExtension (hω : ℵ₀ ≤ #L) (W : ℕ → Type u) [∀ n, LinearOrder (W n)] (Fr : ∀ n, Set ((W n ↪o K) × (Finset (W n) → L → B)))
    -- every condition is equivalent to one of `V₀`: consequence of (1)
    (P₀ : Set (Cond B #L)) (hP : ∀ p, ∃ p₀ ∈ P₀, p ≤ p₀ ∧ p₀ ≤ p)
    -- `G` is a generic filter: fact (3)
    (G : Set P₀) (hG : ∀ {p q}, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q) (hne : G.Nonempty)
    (InD : Set P₀ → Prop) (h3 : ∀ D, InD D → ∀ p ∈ G, (∀ q ≤ p, ∃ r ≤ q, r ∈ D) → ∃ q ∈ G, q ∈ D)
    -- functions of `V` have names in `V₀`: fact (2)
    (InN : (Finset K → L → PName P₀ L) → Prop) (h2 : ∀ F : Finset K → L → L, ∃ c, InN c ∧ ∀ t a, ∃ q ∈ G, (c t a).forces q (F t a))
    -- small sets belong to `V₀`: consequence of (1)
    (d1 : ∀ S : Set B, #S < #L → InD {q | S ⊆ q.1.dom})
    -- `ground_rows`, `frames_nonempty`, `exists_highCof_gt`, `forces_isGen`, `ground_step`, applied in `V₀`, together with (1):
    -- `HighCof` is the same in `V₀` and `V`; and in `hgen`, `Z` and the values of `r` that matter belong to `V₀`
    (row : K → L → B)
    (hrow : ∀ y y', y ≠ y' → InD {q | ∃ (x : L) (r : Prop), q.1.Dec (row y x) r ∧ q.1.Dec (row y' x) (¬ r)} ∧
      ∀ p : P₀, ∃ q ≤ p, ∃ (x : L) (r : Prop), q.1.Dec (row y x) r ∧ q.1.Dec (row y' x) (¬ r))
    (hnon : (Fr 3).Nonempty) (hlim : ∀ n, (Fr n).Nonempty → ∃ y : W n, HighCof L y)
    (hgen : ∀ n, ∀ s ∈ Fr n, ∀ y : W n, HighCof L y → ∀ Z : Set (W n), y ∉ Z → #Z < #L → ∀ (d : L) (r : Finset (W n) → L → Prop),
      InD {q | ∃ w < y, SamePos Z w y ∧ ∀ v : Finset (W n), ↑v ⊆ insert y Z → v.card ≤ 2 → ∀ x < d, q.1.Dec (s.2 (insert w v) x) (r v x)} ∧
      ∀ p : P₀, ∃ q ≤ p, ∃ w < y, SamePos Z w y ∧ ∀ v : Finset (W n), ↑v ⊆ insert y Z → v.card ≤ 2 → ∀ x < d, q.1.Dec (s.2 (insert w v) x) (r v x))
    (hstep : ∀ n, ∀ s ∈ Fr (n + 1), ∀ c, InN c → ∃ s' ∈ Fr n, ∃ i : ℕ → L → L,
      (∀ m, Function.Injective (i m)) ∧ (∀ ξ, ∃ η, HighCof L η ∧ s'.1 ξ = s.1 η) ∧
      (∀ (v : Finset (W n)) (u : Finset (W (n + 1))), v.card ≤ 3 → u.map s.1.toEmbedding = v.map s'.1.toEmbedding →
        ∀ x, s.2 u x = s'.2 v (i v.card x)) ∧
      ∀ (y : W n) (t : Finset (W n)), y ∉ t → t.card ≤ 2 → ∀ a : L, ∀ p : P₀, ∃ q ≤ p, Captured s'.2 (fun t a => c (t.map s'.1.toEmbedding) a) y t a q)
    -- sets that are defined in `V₀` belong to `V₀`
    (d2 : ∀ n, ∀ s' ∈ Fr n, ∀ c, InN c → ∀ y t a, InD {q | Captured s'.2 (fun t a => c (t.map s'.1.toEmbedding) a) y t a q})
    (d3 : ∀ c, InN c → ∀ t t' a, InD {q | ∃ b, (c t a).forces q b ∧ (c t' a).forces q b}) :
    ∃ E : CohenExtension K L B, E.G = Subtype.val '' G := by
  obtain ⟨g, hg⟩ := hne
  refine ⟨{ W := W, Fr := Fr, G := Subtype.val '' G, dir := ?_, small := ?_, row := row, row_ne := ?_, nonempty := hnon, lim := hlim, gen := ?_, step := ?_ }, rfl⟩
  · rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, h1, h2⟩ := hG hp hq
    exact ⟨r, ⟨r, hr, rfl⟩, h1, h2⟩
  · intro S hS
    obtain ⟨q, hq, h⟩ := h3 _ (d1 S hS) g hg fun q _ => by
      obtain ⟨r, hr, h1, h2⟩ := hP ⟨q.1.dom ∪ S, (mk_union_le _ _).trans_lt (add_lt_of_lt hω q.1.small hS), q.1.val⟩
      exact ⟨⟨r, hr⟩, h2.trans (show (⟨_, _, _⟩ : Cond B #L) ≤ q.1 from ⟨subset_union_left, fun _ _ => Iff.rfl⟩), subset_union_right.trans h2.1⟩
    exact ⟨q, ⟨q, hq, rfl⟩, h⟩
  · intro y y' hy
    obtain ⟨q, hq, h⟩ := h3 _ (hrow y y' hy).1 g hg fun q _ => (hrow y y' hy).2 q
    exact ⟨q, ⟨q, hq, rfl⟩, h⟩
  · intro n s hs y hy Z hyZ hZ d r
    obtain ⟨q, hq, h⟩ := h3 _ (hgen n s hs y hy Z hyZ hZ d r).1 g hg fun q _ => (hgen n s hs y hy Z hyZ hZ d r).2 q
    exact ⟨q, ⟨q, hq, rfl⟩, h⟩
  · intro n s hs F
    obtain ⟨c, hc, hcF⟩ := h2 F
    obtain ⟨s', hs', i, h1, h4, h5, h6⟩ := hstep n s hs c hc
    refine ⟨s', hs', i, fun t a => lift P₀ hP (c (t.map s'.1.toEmbedding) a), h1, h4, h5, fun t a => ?_, fun y t hyt ht a => ?_⟩
    · obtain ⟨q, hq, h⟩ := hcF (t.map s'.1.toEmbedding) a
      exact ⟨q, ⟨q, hq, rfl⟩, q, le_rfl, h⟩
    · obtain ⟨q, hq, d, h⟩ := h3 _ (d2 n s' hs' c hc y t a) g hg fun q _ => h6 y t hyt ht a q
      refine ⟨q, ⟨q, hq, rfl⟩, d, ?_⟩
      rintro w hw _ ⟨q', hq', rfl⟩ hle hbits
      obtain ⟨q'', hq'', b, hb1, hb2⟩ := h3 _ (d3 c hc ((insert w t).map s'.1.toEmbedding) ((insert y t).map s'.1.toEmbedding) a) q' hq' fun q₁ hq₁ => by
        obtain ⟨q₂, hq₂, b, hb⟩ := h w hw q₁ (le_trans hq₁ hle) fun v hv x hx => by
          obtain ⟨e, he1, he2⟩ := hbits v hv x hx
          exact ⟨e, ⟨hq₁.1 he1.1, (hq₁.2 _ he1.1).trans he1.2⟩, ⟨hq₁.1 he2.1, (hq₁.2 _ he2.1).trans he2.2⟩⟩
        exact ⟨q₂, hq₂, b, hb⟩
      exact ⟨q'', ⟨q'', hq'', rfl⟩, b, ⟨q'', le_rfl, hb1⟩, ⟨q'', le_rfl, hb2⟩⟩

end V0toV

end Passages
end Erdos1167
