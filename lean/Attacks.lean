import Certificado.BitsCohen
import Transfer.Main
import Transfer.Sanity
import Erdos1167.Partition

/-! Independent semantic tests. None of these propositions is used by a certificate root. -/
namespace Puente.Cohen

open OAI.PartitionConsistency.ForcingQuotient
variable {M X : Type} [SetModel M] [Cod M X] [Small M X] {k : Ic M}

/-- The new predicate on checked coordinates cannot be represented by an old predicate.
    Genericity is only invoked for a dense class *after* obtaining old definability. -/
theorem genuinely_new (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)]
    (a : k.Inacc) (size : k ≤ Ic.mk M X) : ¬ Df M (bit G) := by
  intro d
  obtain ⟨p,hp,x,hx⟩ := g.out.meet (fun p => ∃ x, assigns p x (¬bit G x))
    (by fun_prop) fun p => by
      have free : ∃ x, ¬active p x := by
        by_contra! h
        apply (small p).not_ge
        apply size.trans
        rw [←num_all]
        exact num_mono (by fun_prop) (by fun_prop) fun x _ => h x
      obtain ⟨x,free⟩ := free
      obtain ⟨q,hq,v⟩ := assign a free (¬bit G x)
      exact ⟨q,hq,x,v⟩
  have e : bit G x ↔ ¬bit G x := Iff.of_eq (value hp hx)
  exact (fun h => h (e.mpr h)) (fun h => (e.mp h) h)
end Puente.Cohen

namespace Control1167.Attacks
open Cardinal Set Ordinal Erdos1167
open scoped Classical
universe u

/-- Substituting ordinal successor then forgetting order is extensionally harmless. -/
theorem forgotten_order (κ : Cardinal.{u}) : (κ.ord + 1).card = κ + 1 := by
  rw [Ordinal.card_add_one,Cardinal.card_ord]

/-- At the non-strict club cutoff a cardinal comparison really loses information. -/
theorem wrong_cutoff (κ : Cardinal.{u}) (h : ℵ₀ ≤ κ) :
    (κ.ord + 1).card ≤ κ ∧ ¬ κ.ord + 1 ≤ κ.ord := by
  rw [forgotten_order, Cardinal.add_one_eq h]
  exact ⟨le_rfl, (lt_add_one _).not_ge⟩

theorem strict_cutoff (κ : Cardinal.{u}) (o : Ordinal.{u}) :
    o < κ.ord ↔ o.card < κ := Cardinal.lt_ord

/-- A dense set of refinements can omit the current condition. -/
theorem dense_not_immediate :
    (∀ p : Set Bool, p.Nonempty → ∃ q : Set Bool, q ⊆ p ∧ ∃ x, q = {x}) ∧
    ¬ ∃ x : Bool, (univ : Set Bool) = {x} := by
  constructor
  · rintro p ⟨x,hx⟩
    exact ⟨{x},singleton_subset_iff.mpr hx,x,rfl⟩
  · rintro ⟨x,h⟩
    have t : true ∈ ({x} : Set Bool) := h ▸ (mem_univ true)
    have f : false ∈ ({x} : Set Bool) := h ▸ (mem_univ false)
    exact Bool.false_ne_true ((mem_singleton_iff.mp f).trans (mem_singleton_iff.mp t).symm)

noncomputable def target (i : Bool) : Cardinal.{0} := if i then 2 ^ ℵ₀ else ℵ₀

/-- One colouring admits a witness if the index can be decoupled, and admits
    a size witness if the colour test is dropped, yet admits no correct witness. -/
theorem colour_index :
    (∃ i j : Bool, ∃ H : Set ℕ, #H = target j ∧
      ∀ s : Finset ℕ, s.card = 2 → (↑s : Set ℕ) ⊆ H → true = i) ∧
    (∃ i : Bool, ∃ H : Set ℕ, #H = target i) ∧
    ¬ (∃ i : Bool, ∃ H : Set ℕ, #H = target i ∧
      ∀ s : Finset ℕ, s.card = 2 → (↑s : Set ℕ) ⊆ H → true = i) := by
  have e : #(univ : Set ℕ) = target false := by simp [target]
  refine ⟨⟨true,false,univ,e,fun _ _ _ => rfl⟩,⟨false,univ,e⟩,?_⟩
  rintro ⟨i,H,c,m⟩
  cases i with
  | true =>
    have h : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ₀ :=
      (show #H = 2 ^ ℵ₀ from c) ▸ (mk_set_le H).trans (mk_nat.le)
    exact (cantor ℵ₀).not_ge h
  | false =>
    have ht : ((2 : ℕ) : Cardinal.{0}) ≤ #H := by rw [c]; exact natCast_le_aleph0
    obtain ⟨s,hs⟩ := exists_finset_eq_card ht
    apply Bool.false_ne_true
    symm
    apply m (s.map (Function.Embedding.subtype _)) (by rw [Finset.card_map,hs])
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy
    exact x.property

#print axioms Puente.Cohen.genuinely_new
#print axioms forgotten_order
#print axioms wrong_cutoff
#print axioms strict_cutoff
#print axioms dense_not_immediate
#print axioms colour_index
#print axioms Erdos1167.default_needed
#print axioms Erdos1167.newF_forced
#print axioms Erdos1167.newF_not_holds
end Control1167.Attacks
