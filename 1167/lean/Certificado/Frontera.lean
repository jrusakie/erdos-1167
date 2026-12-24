import Certificado.Fundacion

/-!
Standard finite cardinals, and the precise boundary where external
cardinal comparisons can be used. No infinite cardinality is transferred
by counting points of an external set.
-/
namespace Puente
open StdTypes Cardinal Set
noncomputable section
variable {M α β : Type} [SetModel M] [Cod M α] [Cod M β] [Small M α] [Small M β]

namespace Ic
def nat (M : Type) [SetModel M] (n : ℕ) := mk M (Fin n)

theorem nat_le {n : ℕ} : nat M n ≤ mk M α ↔ (n : Cardinal.{0}) ≤ #α := by
  rw [nat,mk_le,← Cardinal.mk_fin,Cardinal.le_def]
  exact ⟨fun ⟨f,_,hi⟩ => ⟨⟨f,hi⟩⟩,fun ⟨f⟩ => ⟨f,finite_map _,f.injective⟩⟩

theorem le_nat {n : ℕ} : mk M α ≤ nat M n ↔ #α ≤ (n : Cardinal.{0}) := by
  rw [nat,mk_le,← Cardinal.mk_fin,Cardinal.le_def]
  constructor
  · exact fun ⟨f,_,hi⟩ => ⟨⟨f,hi⟩⟩
  · rintro ⟨f⟩
    have := Finite.of_injective _ f.injective
    exact ⟨f,finite_map _,f.injective⟩

@[simp] theorem nat_mono {m n : ℕ} : nat M m ≤ nat M n ↔ m ≤ n := by
  unfold nat
  rw [show mk M (Fin m) = nat M m from rfl,nat_le]
  simp

@[simp] theorem nat_strict {m n : ℕ} : nat M m < nat M n ↔ m < n := by
  rw [← not_le,nat_mono,not_le]

theorem numeral_card (M : Type) [SetModel M] (n : ℕ) :
    card (numeral M n).val = nat M n := by
  rw [← mk_el]
  have e := Cardinal.mk_congr (standardFin M n)
  rw [Cardinal.mk_fin] at e
  exact le_antisymm (le_nat.mpr e.ge) (nat_le.mpr e.le)

theorem nat_lt_omega (M : Type) [SetModel M] (n : ℕ) : nat M n < omega M := by
  rw [omega,← mk_el,← not_le,le_nat]
  have := Infinite.of_injective _ (numeral_mono M).injective
  exact not_le.mpr ((Cardinal.natCast_lt_aleph0 (n := n)).trans_le (aleph0_le_mk _))

variable [StableOmega M]

theorem finite_iff {k : Ic M} : k < omega M ↔ ∃ n, k = nat M n := by
  constructor
  · intro l
    have h := (mem_iff k.on (omega M)).mpr (by rwa [card_set])
    have e : (omega M).set = Puente.omega M := by
      have ho : On (Puente.omega M) := by
        have mt : ∀ x y : Om M, x < y → x.val ε y.val := fun _ _ h => h
        have sub : ∀ x : Om M, ∀ z, z ε x.val → z ε Puente.omega M := by
          intro x z hz
          obtain ⟨n,rfl⟩ := StableOmega.onto x
          obtain ⟨i,_,rfl⟩ := numeral_mem.mp hz
          exact (numeral M i).property
        refine ⟨fun _ h => sub ⟨_,h⟩, fun x hx y hy z hz => ?_⟩
        exact mt ⟨z,sub ⟨y,sub ⟨x,hx⟩ _ hy⟩ _ hz⟩ ⟨x,hx⟩
          (lt_trans (b := (⟨y,sub ⟨x,hx⟩ _ hy⟩ : Om M)) hz hy)
      have le : (omega M).val ≤ (⟨_,ho⟩ : Od M) := least (Emb.refl _)
      rcases le.eq_or_lt with he|hl
      · exact congrArg Subtype.val he
      · obtain ⟨n,hn⟩ := StableOmega.onto (⟨_,hl⟩ : Om M)
        have eq : nat M n = omega M := by
          rw [← numeral_card,hn]
          exact card_set _
        exact (ne_of_lt (nat_lt_omega M n) eq).elim
    rw [e] at h
    obtain ⟨n,hn⟩ := StableOmega.onto (⟨_,h⟩ : Om M)
    exact ⟨n,by rw [← numeral_card,hn]; exact (card_set k).symm⟩
  · rintro ⟨n,rfl⟩
    exact nat_lt_omega _ _

theorem inf_iff : omega M ≤ mk M α ↔ Infinite α := by
  constructor
  · intro h
    obtain ⟨g,_,hi⟩ := infinite.mp h
    exact Infinite.of_injective _ (hi.comp (numeral_mono M).injective)
  · intro i
    by_contra! h
    obtain ⟨n,e⟩ := finite_iff.mp h
    exact not_le.mpr ((Cardinal.natCast_lt_aleph0 (n := n)).trans_le (aleph0_le_mk α)) (le_nat.mp e.le)

theorem mk_fin_iff : mk M α < omega M ↔ Finite α := by
  rw [← not_le,inf_iff,not_infinite_iff_finite]

end Ic

variable {p : Set α} {n : ℕ}

theorem nat_le_num (dp : Df M (fun x => x ∈ p)) :
    Ic.nat M n ≤ num M (fun x => x ∈ p) ↔ (n : Cardinal.{0}) ≤ #p := by
  have : Fact (Df M (fun x => x ∈ p)) := ⟨dp⟩
  rw [num_sub]
  exact Ic.nat_le

theorem num_le_nat (dp : Df M (fun x => x ∈ p)) :
    num M (fun x => x ∈ p) ≤ Ic.nat M n ↔ #p ≤ (n : Cardinal.{0}) := by
  have : Fact (Df M (fun x => x ∈ p)) := ⟨dp⟩
  rw [num_sub]
  exact Ic.le_nat

theorem num_inf [StableOmega M] (dp : Df M (fun x => x ∈ p)) :
    Ic.omega M ≤ num M (fun x => x ∈ p) ↔ p.Infinite := by
  have : Fact (Df M (fun x => x ∈ p)) := ⟨dp⟩
  rw [num_sub]
  exact Ic.inf_iff.trans infinite_coe_iff

end
end Puente
