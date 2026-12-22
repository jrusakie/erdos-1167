import Erdos1167.Basic
import Erdos1167.Pairs
import Erdos1167.LastModel

/-!
# From the theorem `main_V` in `V` to the statement in `W = V[G]`

`G` is a generic filter on Magidor's forcing `P`. The structure `MagidorExtension` lists what has to be known about `V[G]`; the field `eval` is the evaluation
of the theorem `main_V` of `V` (see the comments). `MagidorExtension.not_statement` is the conclusion: the statement of problem 1167 fails in `W`.
-/

open Cardinal Set
universe u
namespace Erdos1167
open CoherentSeq (exists_Iio_ge)

/-- The situation in `W = V[G]`, where `G` is generic for Magidor's forcing `P` over `V`.

* `club a i` means: `a` is the `i`-th point of the generic club. The three clauses about it are evaluations of the theorem `CoherentSeq.exists_club`.
* `lim` is the evaluation of the theorem `CoherentSeq.limit_cardinal`.
* `eval` is the evaluation of the theorem `main_V`. Let `F` be in `W`. There is a function `c` in `V` from the finite subsets of `K` to names, such that `c t` is a name
  of `F t`. The conditions `p` with `Forces c o p` are dense by `main_V`, hence there is one in `G`. Then the clauses below hold, since `G` meets the following sets,
  which belong to `V` and are dense below conditions of `G`: the set `{q | (c t).forces q n}`, if `(c t).Val p n`; and the set `{r | #(Iio b) ≤ #(H r)}`
  (an injection that shows `#(Iio b) ≤ #(H r)` in `V` belongs to `W`). -/
structure MagidorExtension (K L I Γ P : Type u) [LinearOrder K] [LinearOrder L] [LinearOrder I] [Preorder P] where
  G : Set P
  /-- `G` is a filter -/
  dir : ∀ {p q}, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q
  club : L → I → Prop
  club_lt : ∀ {a a' i i'}, club a i → club a' i' → (a < a' ↔ i < i')
  club_onto : ∀ i, ∃ a, club a i
  club_unbounded : ∀ b, ∃ a i, club a i ∧ b < a
  lim : ∀ b : L, ∃ d : L, #(Iio b) < #(Iio d)
  eval : ∀ (F : Finset K → Γ) (o : Γ), ∃ c : Finset K → PName P Γ, (∀ t, ∃ q ∈ G, (c t).forces q (F t)) ∧
    ((∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧ ∀ t ⊆ s, t.card = 3 → ∃ q ∈ G, (c t).forces q n) ∨
     (∃ p ∈ G, ∃ (y : K) (H : P → Set K), (∀ q r, r ≤ q → H q ⊆ H r) ∧ (∀ q, ∀ x ∈ H q, x < y) ∧
        (∀ q ∈ G, q ≤ p → ∀ t : Finset K, ↑t ⊆ insert y (H q) → t.card = 3 → ∃ r ∈ G, (c t).forces r o) ∧
        (∀ b : L, ∃ r ∈ G, #(Iio b) ≤ #(H r))))

namespace MagidorExtension
variable {K L I Γ P : Type u} [LinearOrder K] [LinearOrder L] [LinearOrder I] [Preorder P] (E : MagidorExtension K L I Γ P)
include E

/-- The homogeneous sets for a colouring of `W`. -/
theorem homogeneous (F : Finset K → Γ) (o : Γ) :
    (∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧ ∀ t ⊆ s, t.card = 3 → F t = n) ∨
    (∃ (y : K) (H : Set K), (∀ x ∈ H, x < y) ∧ (∀ t : Finset K, ↑t ⊆ insert y H → t.card = 3 → F t = o) ∧ ∀ b : L, #(Iio b) ≤ #H) := by
  obtain ⟨c, hc, h⟩ := E.eval F o
  have key : ∀ t n, (∃ q ∈ E.G, (c t).forces q n) → F t = n := by
    rintro t n ⟨q, hq, hn⟩
    obtain ⟨q', hq', hF⟩ := hc t
    obtain ⟨r, -, h1, h2⟩ := E.dir hq hq'
    exact (c t).func ((c t).mono h2 hF) ((c t).mono h1 hn)
  rcases h with ⟨n, hn, s, hs, h⟩ | ⟨p, hp, y, H, hmono, hlt, hhom, hlarge⟩
  · exact Or.inl ⟨n, hn, s, hs, fun t ht htc => key t n (h t ht htc)⟩
  · refine Or.inr ⟨y, ⋃ q ∈ E.G, H q, ?_, ?_, ?_⟩
    · intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨q, -, hx⟩ := hx
      exact hlt q x hx
    · intro t ht htc
      have h1 : ∀ s : Finset K, (s : Set K) ⊆ insert y (⋃ q ∈ E.G, H q) → ∃ q ∈ E.G, q ≤ p ∧ (s : Set K) ⊆ insert y (H q) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact fun _ => ⟨p, hp, le_rfl, by simp⟩
        | insert x s hxs ih =>
          intro hs
          rw [Finset.coe_insert, insert_subset_iff] at hs
          obtain ⟨q, hq, hqp, hsq⟩ := ih hs.2
          rcases hs.1 with rfl | hx
          · exact ⟨q, hq, hqp, by rw [Finset.coe_insert]; exact insert_subset (mem_insert _ _) hsq⟩
          · simp only [mem_iUnion] at hx
            obtain ⟨q', hq', hx⟩ := hx
            obtain ⟨r, hr, h1, h2⟩ := E.dir hq hq'
            refine ⟨r, hr, h1.trans hqp, ?_⟩
            rw [Finset.coe_insert]
            exact insert_subset (mem_insert_of_mem _ (hmono _ _ h2 hx)) (hsq.trans (insert_subset_insert (hmono _ _ h1)))
      obtain ⟨q, hq, hqp, htq⟩ := h1 t ht
      exact key t o (hhom q hq hqp t htq htc)
    · intro b
      obtain ⟨r, hr, h1⟩ := hlarge b
      exact h1.trans (mk_le_mk_of_subset (subset_iUnion₂ (s := fun q _ => H q) r hr))

/-- All initial segments of `lam` are smaller than `lam`. -/
theorem mk_Iio_lt (b : L) : #(Iio b) < #L := by
  obtain ⟨d, hd⟩ := E.lim b
  exact hd.trans_le (mk_set_le _)

/-- `lam` is a limit cardinal in `W`. -/
theorem succ_lt [WellFoundedLT L] {c : Cardinal.{u}} (hc : c < #L) : Order.succ c < #L := by
  obtain ⟨b, hb⟩ := exists_Iio_ge hc
  obtain ⟨d, hd⟩ := E.lim b
  exact (Order.succ_le_of_lt (hb.trans_lt hd)).trans_lt (E.mk_Iio_lt d)

/-- The cofinality of `lam` in `W` is the cofinality of `chi`. -/
theorem cof_eq [WellFoundedLT L] [WellFoundedLT I] : (#L).ord.cof = Order.cof I := by
  have h1 : Ordinal.type (α := L) (· < ·) = (#L).ord := by
    refine le_antisymm (not_lt.1 fun h => ?_) (ord_le_type _)
    obtain ⟨b, hb⟩ := Ordinal.typein_surj (α := L) (· < ·) h
    have h2 := congrArg Ordinal.card hb
    rw [Ordinal.card_typein, card_ord] at h2
    exact (E.mk_Iio_lt b).ne h2
  rw [← h1, Ordinal.cof_type]
  choose c hc using E.club_onto
  refine (Order.cof_congr_of_strictMono (f := c) (fun i j hij => (E.club_lt (hc i) (hc j)).2 hij) fun b => ?_).symm
  obtain ⟨a, i, ha, hb⟩ := E.club_unbounded b
  refine ⟨c i, ⟨i, rfl⟩, hb.le.trans (not_lt.1 fun h => ?_)⟩
  exact lt_irrefl _ ((E.club_lt (hc i) ha).1 h)

/-- The positive relation `|K| → (lam + 1, (4)_J)³`; the first homogeneous set is `H ∪ {y}`, where `y` is above `H`. -/
theorem arrow {J : Type u} (e : Γ ≃ Option J) [WellFoundedLT L] : Arrow #K 3 (fun i : Option J => i.elim #L fun _ => 4) := by
  refine arrow_of_le rfl fun f => ?_
  rcases E.homogeneous (fun t => e.symm (f t)) (e.symm none) with ⟨n, hn, s, hs, h⟩ | ⟨y, H, -, hhom, hlarge⟩
  · refine ⟨e n, s, ?_, fun t ht hts => ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j, e n = some j := by
        cases hen : e n with
        | none => exact absurd (by rw [← hen, Equiv.symm_apply_apply]) hn
        | some j => exact ⟨j, rfl⟩
      rw [hj]
      simp [hs]
    · rw [← h t (by exact_mod_cast hts) ht, Equiv.apply_symm_apply]
  · refine ⟨none, insert y H, ?_, fun t ht hts => ?_⟩
    · refine le_trans (not_lt.1 fun hlt => ?_) (mk_le_mk_of_subset (subset_insert _ _))
      obtain ⟨b, hb⟩ := exists_Iio_ge (E.succ_lt hlt)
      exact absurd (hb.trans (hlarge b)) (not_le.2 (Order.lt_succ _))
    · exact e.symm.injective (hhom t hts ht)

omit [LinearOrder K] [LinearOrder L] [LinearOrder I] [Preorder P] E in
/-- A positive relation is preserved if the first cardinal increases. -/
theorem arrow_mono_left {μ μ' : Cardinal.{u}} (h : μ ≤ μ') {r : ℕ} {ν : Γ → Cardinal.{u}} (hA : Arrow μ r ν) : Arrow μ' r ν := by
  classical
  intro A hAc f
  obtain ⟨B, hB⟩ := le_mk_iff_exists_set.1 (h.trans hAc.ge)
  obtain ⟨i, H, hH, h1⟩ := hA B hB fun s => f (s.map (Function.Embedding.subtype _))
  refine ⟨i, Subtype.val '' H, by rw [mk_image_eq Subtype.val_injective, hH], fun s hs hsH => ?_⟩
  have hsB : ∀ x ∈ s, x ∈ B := fun x hx => by
    obtain ⟨z, -, rfl⟩ := hsH hx
    exact z.2
  have h2 : (s.subtype (· ∈ B)).map (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem hsB
  rw [← h2]
  refine h1 _ (by rw [← hs, ← Finset.card_map (Function.Embedding.subtype (· ∈ B)), h2]) fun x hx => ?_
  obtain ⟨z, hz, hzx⟩ := hsH (Finset.mem_subtype.1 (Finset.mem_coe.1 hx))
  rwa [← Subtype.ext hzx]

/-- In `W` the cofinality of `lam` is `chi = mu⁺`. -/
theorem cof_eq_succ [WellFoundedLT L] [WellFoundedLT I] {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hI : #I = Order.succ μ) (hIi : ∀ i : I, #(Iio i) < #I) :
    (#L).ord.cof = Order.succ μ := by
  have hreg : (#I).IsRegular := hI ▸ isRegular_succ hμ.le
  rw [E.cof_eq, ← hI, ← hreg.cof_ord, ← Ordinal.cof_type]
  congr 1
  refine le_antisymm (not_lt.1 fun h => ?_) (ord_le_type _)
  obtain ⟨b, hb⟩ := Ordinal.typein_surj (α := I) (· < ·) h
  have h2 := congrArg Ordinal.card hb
  rw [Ordinal.card_typein, card_ord] at h2
  exact (hIi b).ne h2

/-- **Theorem A**, evaluated in `W`: `lam` is a singular limit cardinal, `lam ↛ (lam, (3)_ω)²`, and `2 ^ lam → (lam, (4)_ω)³`.
The hypotheses are about cardinals that `W` does not change: `mu` has cofinality `ω`, `chi = mu⁺ = 2 ^ mu`, and there are at least `|K|` subsets of `lam`. -/
theorem relations (e : Γ ≃ Option (ULift.{u} ℕ)) [WellFoundedLT L] [WellFoundedLT I] (hK : #K ≤ 2 ^ #L)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ) (hI : #I = Order.succ μ) (hIi : ∀ i : I, #(Iio i) < #I) :
    ℵ₀ < #L ∧ (#L).ord.cof < #L ∧ (∀ c < #L, Order.succ c < #L) ∧
      ¬ Combinatorics.cardinalPartitionRel #L 2 Ordinal.omega0 (targets #L 3) ∧
      Combinatorics.cardinalPartitionRel (2 ^ #L) 3 Ordinal.omega0 (targets #L 4) := by
  have hcl := E.cof_eq_succ hμ hI hIi
  have h1 : Order.succ μ ≤ #L := hcl ▸ Ordinal.cof_ord_le #L
  have hL : ℵ₀ < #L := hμ.trans ((Order.lt_succ μ).trans_le h1)
  refine ⟨hL, hcl ▸ E.succ_lt ((Order.lt_succ μ).trans_le h1), fun c hc => E.succ_lt hc, not_pairs hμ hcof h2 hL.le hcl, ?_⟩
  obtain ⟨E', hE⟩ := exists_colour_equiv.{u}
  have : Nonempty (Ordinal.omega0 : Ordinal.{u}).ToType := ⟨E'.symm none⟩
  refine cardinalPartitionRel_iff.2 ((arrow_mono_left hK (E.arrow e)).congr E'.symm fun i => ?_)
  have h := hE #L 4 (E'.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Hence the statement of problem 1167 fails in `W`. -/
theorem not_statement (e : Γ ≃ Option (ULift.{u} ℕ)) [WellFoundedLT L] [WellFoundedLT I] (hK : #K ≤ 2 ^ #L)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ) (hI : #I = Order.succ μ) (hIi : ∀ i : I, #(Iio i) < #I) :
    ¬ Statement.{u} :=
  Erdos1167.not_statement hμ hcof h2 (E.relations e hK hμ hcof h2 hI hIi).1.le (E.cof_eq_succ hμ hI hIi) (arrow_mono_left hK (E.arrow e))

end MagidorExtension
end Erdos1167
