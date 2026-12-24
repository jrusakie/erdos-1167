import Erdos1167.Partition

/-! Mathematical controls for two nearby but false statements.
They use precisely the original partition predicate. -/
namespace Control1167.Boundary
open Cardinal Set Ordinal Combinatorics Erdos1167
open scoped Classical
universe u

theorem jump {μ : Cardinal.{u}} (h : ℵ₀ ≤ μ) (r : ℕ) {Γ : Type u} (a : Γ)
    {k : Γ → Cardinal.{u}} (ka : k a = 2 ^ μ) (kb : ∀ i, i ≠ a → k i = r) :
    Arrow (2 ^ μ) (r+1) (fun i => k i + 1) ∧ ¬ Arrow μ r k := by
  constructor
  · intro A hA f
    by_cases nonzero : ∃ t : Finset A, t.card = r+1 ∧ f t ≠ a
    · obtain ⟨t,c,ne⟩ := nonzero
      refine ⟨f t,(t : Set A),?_,fun s cs sub => ?_⟩
      · change #t = k (f t) + 1
        rw [kb _ ne]
        rw [mk_coe_finset,c,Nat.cast_add,Nat.cast_one]
      · have e := Finset.eq_of_subset_of_card_le
          (show s ⊆ t from fun x hx => sub hx) (c.trans cs.symm).le
        rw [e]
    · refine ⟨a,univ,?_,fun s cs _ => by_contra fun ne => nonzero ⟨s,cs,ne⟩⟩
      change #(univ : Set A) = k a + 1
      rw [mk_univ,hA,ka,Cardinal.add_one_eq (h.trans (Cardinal.cantor μ).le)]
  · intro bad
    obtain ⟨i,H,c,m⟩ := bad μ.ord.ToType (mk_ord_toType μ) fun _ => a
    by_cases same : i = a
    · rw [same,ka] at c
      exact (Cardinal.cantor μ).not_ge (c ▸ (mk_set_le H).trans (mk_ord_toType μ).le)
    · rw [kb i same] at c
      obtain ⟨t,ht,ct⟩ := mk_set_eq_nat_iff_finset.mp c
      exact same (m t ct ht.subset).symm

/-- Drop only the requirement that the ordinal of colours be at least two. -/
theorem one_colour :
    ¬ (∀ (r : ℕ), 2 ≤ r → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →
      ∀ (γ : Ordinal.{u}), ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) < κ α) →
        cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) →
        cardinalPartitionRel lam r γ κ) := by
  intro s
  let γ : Ordinal.{u} := 1
  obtain ⟨e⟩ := (mk_eq_nat_iff (α := γ.ToType) (n := 1)).mp (by simp [γ])
  let a := e.symm 0
  let _ : Nonempty γ.ToType := ⟨a⟩
  let κ (_ : γ.ToType) : Cardinal.{u} := 2 ^ ℵ₀
  obtain ⟨up,down⟩ := jump (μ := ℵ₀) le_rfl 2 a (k := κ) rfl
    (fun i hi => (hi (e.injective (Subsingleton.elim _ _))).elim)
  exact down (cardinalPartitionRel_iff.mp
    (s 2 le_rfl ℵ₀ le_rfl γ κ
      (fun _ => (natCast_lt_aleph0 (n := 2)).trans (Cardinal.cantor _))
      (cardinalPartitionRel_iff.mpr up)))

/-- Replace only the strict lower bound on every target by a weak one. -/
theorem weak_targets :
    ¬ (∀ (r : ℕ), 2 ≤ r → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →
      ∀ (γ : Ordinal.{u}), 2 ≤ γ → ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) ≤ κ α) →
        cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) →
        cardinalPartitionRel lam r γ κ) := by
  intro s
  let γ : Ordinal.{u} := 2
  obtain ⟨e⟩ := (mk_eq_nat_iff (α := γ.ToType) (n := 2)).mp (by simp [γ])
  let a := e.symm 0
  let _ : Nonempty γ.ToType := ⟨a⟩
  let κ (i : γ.ToType) : Cardinal.{u} := if i = a then 2 ^ ℵ₀ else (2 : ℕ)
  obtain ⟨up,down⟩ := jump (μ := ℵ₀) le_rfl 2 a (k := κ) (ite_eq_left rfl)
    (fun _ h => ite_eq_right h)
  have size (i) : ((2 : ℕ) : Cardinal.{u}) ≤ κ i := by
    unfold κ
    split
    · exact (natCast_lt_aleph0 (n := 2)).le.trans (Cardinal.cantor _).le
    · exact le_rfl
  exact down (cardinalPartitionRel_iff.mp (s 2 le_rfl ℵ₀ le_rfl γ le_rfl κ size
    (cardinalPartitionRel_iff.mpr up)))

#print axioms jump
#print axioms one_colour
#print axioms weak_targets
end Control1167.Boundary
