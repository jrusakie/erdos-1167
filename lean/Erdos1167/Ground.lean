import Erdos1167.CohenExt
import Erdos1167.Frames

/-!
# What is applied in the ground model `V₀`

`frames K L B W` is the set of all pairs `(f, pt)`, where `f : W ↪o K` and `pt` is a frame on `W`. The theorems of this file are applied in `V₀`
with orders `W 0, …, W 3` of type `(ν 0)⁺, …, (ν 3)⁺`, where `2 ^ 2 ^ lam ≤ ν 0`, `expn (ν n) 5 ≤ ν (n + 1)` and `(ν 3)⁺ ≤ kappa`.
The map `row` is any injection of `K × L` into `B`. They show that the sets `Fr n = frames K L B (W n)` satisfy, in the Cohen extension, the clauses of the structure `CohenExtension`.
-/

open Cardinal Set
universe u
namespace Erdos1167
open Frames

variable {K L B W W' : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder W] [LinearOrder W']

omit [LinearOrder L] in
/-- **`Cond B #L` is `lam`-directed closed**: a directed set of fewer than `lam` conditions has a lower bound. -/
theorem directed_closed (hL : (#L).IsRegular) (D : Set (Cond B #L)) (hD : #D < #L) (hdir : ∀ p ∈ D, ∀ q ∈ D, ∃ r ∈ D, r ≤ p ∧ r ≤ q) :
    ∃ q : Cond B #L, ∀ p ∈ D, q ≤ p := by
  refine ⟨⟨⋃ p : D, p.1.dom, (card_iUnion_lt_iff_forall_of_isRegular hL hD).2 fun p => p.1.small, fun b => ∃ p ∈ D, b ∈ p.dom ∧ p.val b⟩, fun p hp => ?_⟩
  refine ⟨subset_iUnion (fun p : D => p.1.dom) ⟨p, hp⟩, fun b hb => ⟨?_, fun h => ⟨p, hp, hb, h⟩⟩⟩
  rintro ⟨p', hp', hb', h⟩
  obtain ⟨r, -, h1, h2⟩ := hdir p hp p' hp'
  exact (h1.2 b hb).1 ((h2.2 b hb').2 h)

/-- All pairs of an embedding of `W` into `K` and a frame on `W`. -/
def frames (K L B W : Type u) [LinearOrder K] [LinearOrder W] : Set ((W ↪o K) × (Finset W → L → B)) := {s | IsFrame s.2}

/-- A small set in a regular well-order is strictly bounded. -/
theorem exists_strict_bound (hW : (#W).IsRegular) (hWi : ∀ a : W, #(Iio a) < #W) (S : Set W) (hS : #S < #W) :
    ∃ d, ∀ s ∈ S, s < d := by
  obtain ⟨d, hd⟩ := Frames.exists_bound hW hWi hS (fun s : S => (s : W))
  exact ⟨d, fun s hs => hd ⟨s, hs⟩⟩

/-- Points of cofinality `lam` are unbounded in every regular well-order of size `> lam`. -/
theorem exists_highCof_gt [WellFoundedLT L] [WellFoundedLT W] (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    (hW : (#W).IsRegular) (hWi : ∀ a : W, #(Iio a) < #W) (hLW : #L < #W) (η : W) : ∃ y, η < y ∧ HighCof L y := by
  have hstep : ∀ (a : L) (g : ∀ b, b < a → W), ∃ d, η < d ∧ ∀ b (hb : b < a), g b hb < d := by
    intro a g
    obtain ⟨d, hd⟩ := exists_strict_bound hW hWi (insert η (range fun b : Iio a => g b.1 b.2))
      (mk_insert_le.trans_lt (add_lt_of_lt hW.aleph0_le (mk_range_le.trans_lt ((hLi a).trans hLW)) (one_lt_aleph0.trans_le hW.aleph0_le)))
    exact ⟨d, hd _ (mem_insert _ _), fun b hb => hd _ (mem_insert_of_mem _ ⟨⟨b, hb⟩, rfl⟩)⟩
  choose st hst1 hst2 using hstep
  let e : L → W := wellFounded_lt.fix st
  have he : ∀ a, e a = st a fun b _ => e b := fun a => wellFounded_lt.fix_eq st a
  have he1 : ∀ a, η < e a := fun a => by rw [he]; exact hst1 _ _
  have he2 : ∀ a b, b < a → e b < e a := fun a b hb => by
    rw [he a]; exact hst2 a (fun b _ => e b) b hb
  have hne : {d | ∀ a, e a < d}.Nonempty := by
    obtain ⟨d, hd⟩ := exists_strict_bound hW hWi (range e) (mk_range_le.trans_lt hLW)
    exact ⟨d, fun a => hd _ ⟨a, rfl⟩⟩
  have hLne : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le hL.aleph0_le).ne'
  refine ⟨wellFounded_lt.min _ hne, (he1 hLne.some).trans (wellFounded_lt.min_mem _ hne hLne.some), fun Z hZ hZc => ?_⟩
  have h1 : ∀ z : Z, ∃ a, z.1 ≤ e a := by
    intro z
    by_contra hcon
    push Not at hcon
    have hm : z.1 ∈ {d | ∀ a, e a < d} := hcon
    exact wellFounded_lt.not_lt_min _ hm (hZ z.2)
  choose a ha using h1
  obtain ⟨d, hd⟩ := Frames.exists_bound hL hLi hZc a
  exact ⟨e d, wellFounded_lt.min_mem _ hne d, fun z hz => (ha ⟨z, hz⟩).trans_lt (he2 _ _ (hd ⟨z, hz⟩))⟩

/-- There are as many points of cofinality `lam` as points. -/
theorem mk_highCof [WellFoundedLT L] [WellFoundedLT W] (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    (hW : (#W).IsRegular) (hWi : ∀ a : W, #(Iio a) < #W) (hLW : #L < #W) : #{y : W | HighCof L y} = #W := by
  refine le_antisymm (mk_set_le _) (not_lt.1 fun h => ?_)
  obtain ⟨d, hd⟩ := exists_strict_bound hW hWi _ h
  obtain ⟨y, hy, hy'⟩ := exists_highCof_gt hL hLi hW hWi hLW d
  exact lt_asymm hy (hd y hy')

omit [LinearOrder L] in
/-- There are frames on `W`, and embeddings of `W` into `K`. -/
theorem frames_nonempty [WellFoundedLT K] [WellFoundedLT W] (hW : ℵ₀ ≤ #W) (hWi : ∀ a : W, #(Iio a) < #W)
    (hWK : #W ≤ #K) (hWB : #W ≤ #B) (hLB : #L ≤ #B) : (frames K L B W).Nonempty := by
  have h1 : #(Finset W × L) ≤ #B := by
    have : Infinite W := infinite_iff.2 hW
    rw [mk_prod, lift_id, lift_id, mk_finset_of_infinite]
    exact mul_le_of_le (hW.trans hWB) hWB hLB
  obtain ⟨j⟩ := h1
  have h2 : Nonempty (W ↪o K) := by
    obtain ⟨φ, -⟩ := exists_emb (Ω := W) (H := (univ : Set K)) fun a => by rw [mk_univ]; exact (hWi a).trans_le hWK
    exact ⟨φ⟩
  exact ⟨(h2.some, fun v x => j (v, x)), fun v v' x x' _ _ h => by simpa using j.injective h⟩

omit [LinearOrder K] [LinearOrder L] in
/-- The conditions that decide two rows of the generic function differently are dense. -/
theorem ground_rows (hL : ℵ₀ ≤ #L) (row : K × L ↪ B) {y y' : K} (hne : y ≠ y') (p : Cond B #L) :
    ∃ q ≤ p, ∃ (x : L) (r : Prop), q.Dec (row (y, x)) r ∧ q.Dec (row (y', x)) (¬ r) := by
  classical
  have hinj : ∀ z : K, Function.Injective fun x => row (z, x) := fun z x x' h => (Prod.mk.inj (row.injective h)).2
  obtain ⟨x, hx⟩ : ∃ x : L, row (y, x) ∉ p.dom ∧ row (y', x) ∉ p.dom := by
    by_contra hcon
    push Not at hcon
    have h1 : (univ : Set L) ⊆ (fun x => row (y, x)) ⁻¹' p.dom ∪ (fun x => row (y', x)) ⁻¹' p.dom := fun x _ => by
      by_cases h : row (y, x) ∈ p.dom
      · exact Or.inl h
      · exact Or.inr (hcon x h)
    have h2 : ∀ z : K, #((fun x => row (z, x)) ⁻¹' p.dom) < #L := fun z =>
      (mk_preimage_of_injective _ _ (hinj z)).trans_lt p.small
    have h3 := ((mk_le_mk_of_subset h1).trans (mk_union_le _ _)).trans_lt (add_lt_of_lt hL (h2 y) (h2 y'))
    rw [mk_univ] at h3
    exact lt_irrefl _ h3
  have hb : row (y, x) ≠ row (y', x) := fun h => hne (Prod.mk.inj (row.injective h)).1
  have hfin : #(insert (row (y, x)) {row (y', x)} : Set B) < #L :=
    (lt_aleph0_of_finite _).trans_le hL
  refine ⟨⟨p.dom ∪ insert (row (y, x)) {row (y', x)}, (mk_union_le _ _).trans_lt (add_lt_of_lt hL p.small hfin),
    fun b => if b ∈ p.dom then p.val b else b = row (y, x)⟩, ⟨subset_union_left, fun b hb => ?_⟩, x, True, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [hb]
  · exact Or.inr (mem_insert _ _)
  · simp [hx.1]
  · exact Or.inr (mem_insert_of_mem _ rfl)
  · simp [hx.2, hb.symm]

/-- **The step, in `V₀`.** Let `F` be a name of a function from the finite subsets of `K` to functions `lam → lam`. -/
theorem ground_step [WellFoundedLT L] [WellFoundedLT W] [WellFoundedLT W']
    (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    {ν ν' : Cardinal.{u}} (hν : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #L) ≤ ν) (hνν : expn ν 5 ≤ ν')
    (hW : #W = Order.succ ν') (hWi : ∀ a : W, #(Iio a) < #W)
    (hW' : #W' = Order.succ ν) (hWi' : ∀ a : W', #(Iio a) < #W')
    (s : (W ↪o K) × (Finset W → L → B)) (hs : s ∈ frames K L B W) (F : Finset K → L → PName (Cond B #L) L) :
    ∃ s' ∈ frames K L B W', ∃ i : ℕ → L → L,
      (∀ m, Function.Injective (i m)) ∧
      (∀ ξ, ∃ η, HighCof L η ∧ s'.1 ξ = s.1 η) ∧
      (∀ (v : Finset W') (u : Finset W), v.card ≤ 3 → u.map s.1.toEmbedding = v.map s'.1.toEmbedding →
        ∀ x, s.2 u x = s'.2 v (i v.card x)) ∧
      ForcesCaptures s'.2 (fun t a => F (t.map s'.1.toEmbedding) a) := by
  have hLν : #L < ν := (cantor _).trans ((cantor _).trans_le hν)
  have hνν' : ν ≤ ν' := by
    refine le_trans ?_ hνν
    change ν ≤ 2 ^ (2 ^ (2 ^ (2 ^ (2 ^ ν))))
    exact (cantor _).le.trans ((cantor _).le.trans ((cantor _).le.trans ((cantor _).le.trans (cantor _).le)))
  have hWr : (#W).IsRegular := hW ▸ isRegular_succ (hω.le.trans (hLν.le.trans hνν'))
  have hLW : #L < #W := hW ▸ (hLν.trans_le hνν').trans (Order.lt_succ _)
  let H : Set W := {y : W | HighCof L y}
  have hH : Order.succ (expn ν 5) ≤ #H := by
    rw [mk_highCof hL hLi hWr hWi hLW, hW]
    exact Order.succ_le_succ hνν
  let ι : H ↪o W := OrderEmbedding.subtype _
  let pt : Finset H → L → B := fun v x => s.2 (v.map ι.toEmbedding) x
  have hpt : IsFrame pt := by
    intro v v' x x' hv hv' h
    obtain ⟨h1, h2⟩ := hs _ _ x x' (by rwa [Finset.card_map]) (by rwa [Finset.card_map]) h
    exact ⟨Finset.map_injective _ h1, h2⟩
  obtain ⟨g, pt', i, hpt', hi, h1, h2⟩ := forces_captures hL hω hLi hLs hν hH hW' hWi' pt hpt
    (fun t a => F (t.map (ι.trans s.1).toEmbedding) a)
  refine ⟨(g.trans (ι.trans s.1), pt'), hpt', i, hi, fun ξ => ⟨g ξ, (g ξ).2, rfl⟩, ?_, ?_⟩
  · intro v u hv huv x
    have h3 : u = (v.map g.toEmbedding).map ι.toEmbedding := by
      apply Finset.map_injective s.1.toEmbedding
      rw [huv, Finset.map_map, Finset.map_map]
      rfl
    rw [h3]
    exact h1 v hv x
  · convert h2 using 3 with t a
    rw [Finset.map_map]
    rfl

end Erdos1167
