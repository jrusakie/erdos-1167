import Erdos1167.Basic
import Erdos1167.Pairs
import Erdos1167.Frames

/-!
# From the theorem `main_V` in `V` to the statement in `W = V[G]`

`G` is a generic filter on Magidor's forcing `P`. The structure `MagidorExtension` lists what has to be known about `V[G]`; the field `eval` is the evaluation
of the theorem `main_V` of `V` (see the comments). `MagidorExtension.not_statement` is the conclusion: the statement of problem 1167 fails in `W`.
-/

open Cardinal Set
universe u
namespace Erdos1167

/-- The situation in `W = V[G]`: every colouring of the triples is as in the theorem `main_V` of `V`.

Let `F` be in `W`. There is a function `c` in `V` from the finite subsets of `K` to names, such that `c t` is a name of `F t`. The conditions `p` with `Forces c o p`
are dense by `main_V`, hence there is one in `G`. Then the clauses below hold, since `G` meets the following sets, which belong to `V` and are dense below conditions of `G`:
* `{q | (c t).forces q n}` is dense below `p` if `(c t).Val p n`;
* `{r | #(Iio b) ≤ #(H r)}` is dense below `p` (an injection that shows `#(Iio b) ≤ #(H r)` in `V` belongs to `W`). -/
structure MagidorExtension (K L Γ P : Type u) [LinearOrder K] [LinearOrder L] [Preorder P] where
  G : Set P
  /-- `G` is a filter -/
  dir : ∀ {p q}, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q
  eval : ∀ (F : Finset K → Γ) (o : Γ), ∃ c : Finset K → PName P Γ, (∀ t, ∃ q ∈ G, (c t).forces q (F t)) ∧
    ((∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧ ∀ t ⊆ s, t.card = 3 → ∃ q ∈ G, (c t).forces q n) ∨
     (∃ p ∈ G, ∃ (y : K) (H : P → Set K), (∀ q r, r ≤ q → H q ⊆ H r) ∧ (∀ q, ∀ x ∈ H q, x < y) ∧
        (∀ q ∈ G, q ≤ p → ∀ t : Finset K, ↑t ⊆ insert y (H q) → t.card = 3 → ∃ r ∈ G, (c t).forces r o) ∧
        (∀ b : L, ∃ r ∈ G, #(Iio b) ≤ #(H r))))

namespace MagidorExtension
variable {K L Γ P : Type u} [LinearOrder K] [LinearOrder L] [Preorder P] (E : MagidorExtension K L Γ P)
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

omit [LinearOrder K] [Preorder P] E in
/-- Every cardinal below the size of a well-order is bounded by the size of an initial segment. -/
theorem exists_Iio_ge [WellFoundedLT L] {c : Cardinal.{u}} (hc : c < #L) : ∃ b : L, c ≤ #(Iio b) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, -⟩ := Frames.exists_emb (Ω := L) (W := c.ord.ToType) (H := univ) fun a => by simpa using hcon a
  exact absurd (mk_le_of_injective φ.injective) (by simpa using hc)

/-- The positive relation `|K| → (lam + 1, (4)_J)³`; the first homogeneous set is `H ∪ {y}`, where `y` is above `H`. -/
theorem arrow {J : Type u} (e : Γ ≃ Option J) [WellFoundedLT L] (hlim : ∀ c < #L, Order.succ c < #L) :
    Arrow #K 3 (fun i : Option J => i.elim #L fun _ => 4) := by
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
      obtain ⟨b, hb⟩ := exists_Iio_ge (hlim _ hlt)
      exact absurd (hb.trans (hlarge b)) (not_le.2 (Order.lt_succ _))
    · exact e.symm.injective (hhom t hts ht)

/-- **Theorem A**, evaluated in `W`: the statement of problem 1167 fails. The hypotheses are the facts of cardinal arithmetic that hold in `W`. -/
theorem not_statement {e : Γ ≃ Option (ULift.{u} ℕ)} [WellFoundedLT L] (hlim : ∀ c < #L, Order.succ c < #L) (hK : #K = 2 ^ #L)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ) (hL : ℵ₀ ≤ #L)
    (hcl : (#L).ord.cof = Order.succ μ) : ¬ Statement.{u} :=
  Erdos1167.not_statement hμ hcof h2 hL hcl (hK ▸ E.arrow e hlim)

end MagidorExtension
end Erdos1167
