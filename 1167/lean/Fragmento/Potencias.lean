import Fragmento.Tamanos
import Fragmento.Conservativa

/-!
Preservation of successors and exact powers. The reference cardinal
for Cohen can be written as 2^r in the ground. It need not be a
successor cardinal.
-/
namespace Puente.Bounded
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M P X : Type} [SetModel M] [Countable M]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] [Cod M X] [Small M X]
  {k χ r : Ic M}

def next (k : Ic M) : ℕ → Ic M
  | 0 => k
  | n+1 => (next k n).succ

omit [Countable M] in
theorem next_ge (k : Ic M) (n : ℕ) : k ≤ next k n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (Ic.lt_succ _).le

omit [Countable M] in
theorem next_le (k : Ic M) (n : ℕ) : next k n ≤ k.tower n := by
  induction n with
  | zero => rw [next,Ic.tower_zero]
  | succ n ih =>
    rw [next,Ic.tower_succ]
    exact Ic.succ_le.mpr (ih.trans_lt (Ic.lt_exp _))

theorem Chain.step (h : Chain k P) (G : GenericFilter P) [Fact (Gen M G)]
    (i : Ic.omega M ≤ k) (v : k ≤ r) : (target G r).succ = target G r.succ :=
  le_antisymm (Ic.succ_le.mpr (h.strict i (v.trans_lt (Ic.lt_succ _)) G (Ic.lt_succ _)))
    (succUp G (i.trans v))

theorem Chain.successors (h : Chain k P) (G : GenericFilter P) [Fact (Gen M G)]
    (i : Ic.omega M ≤ k) (n : ℕ) : next (target G k) n = target G (next k n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [next,ih,h.step G i (next_ge _ _)]
    rfl

theorem mag_power (c : Mag.Sequence k χ) (G : GenericFilter c.Forcing) [Fact (Gen M G)] :
    (target G k).exp = target G k.exp :=
  le_antisymm (Chain.power_le G c.chain c.a.inf le_rfl (mag_size c))
    (lift_into_power G (Ic.mk_V _).le)

theorem cohen_power (a : k.Inacc) (l : k ≤ r) (s : Ic.mk M X = r.exp)
    (H : GenericFilter (Cohen k X)) [Fact (Gen M H)] :
    (target H k).exp = target H r.exp := by
  have i := a.inf.trans l
  have j := i.trans (Ic.lt_exp _).le
  have : Nonempty X := ⟨(Ic.infinite.mp (j.trans_eq s.symm)).choose Om.zero⟩
  have : Nonempty (Cohen k X) := ⟨Cohen.empty a.uncountable⟩
  refine le_antisymm (Chain.power_le H (Chain.cohen a) i l (cohen_size i l s.le))
    (Cohen.many H a ?_)
  exact (Ic.pair_le j (Ic.mk_V _).le
    ((Ic.mk_V _).trans_le (l.trans (Ic.lt_exp _).le))).trans_eq s.symm

end
end Puente.Bounded

