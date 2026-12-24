import OAI.SetTheory.PartitionConsistency.Logic.Completeness
import OAI.SetTheory.PartitionConsistency.Logic.SetLanguage

/-!
Closed consequences and consistency for the exact calculus used by #1167.
The zero-variable convention needs a witness. We prove that it is supplied by
ZF and give a counterexample to its unqualified generalization.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.Formula

namespace Erdos1167.Certificate

theorem at_zero (T : Theory) : T.at 0 = T := by
  have he : (Fin.elim0 : Fin 0 → Fin 0) = id := Subsingleton.elim _ _
  ext φ
  simp [Theory.at, he]

theorem closed_consistency {T : Theory} (h : Consistent T) : ¬ Derives T .bot := by
  simpa only [at_zero] using h 0

/-- All the parameters of an open contradiction can be identified with the
fresh variable of a *single* existential elimination. -/
theorem close_contradiction {T : Theory} {p : Formula 1} (inh : Derives T (.ex p))
    {n : ℕ} (d : Derives (T.at n) .bot) : Derives T .bot := by
  refine Derives.exE inh ?_
  have h := Derives.rename (fun _ : Fin n => (0 : Fin 1)) d
  refine Derives.weaken ?_ h
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  apply Set.mem_insert_of_mem
  refine ⟨q, hq, ?_⟩
  rw [Formula.rename_comp, Formula.raise]
  exact congrArg (fun r : Fin 0 → Fin 1 => q.rename r) (Subsingleton.elim _ _)

theorem consistent_iff_closed {T : Theory} {p : Formula 1} (inh : Derives T (.ex p)) :
    Consistent T ↔ ¬ Derives T .bot :=
  ⟨closed_consistency, fun h _ d => h (close_contradiction inh d)⟩

theorem consistent_iff_closed_of_ZF {T : Theory} (h : SetLanguage.ZF ⊆ T) :
    Consistent T ↔ ¬ Derives T .bot :=
  consistent_iff_closed (p := SetLanguage.empty 0)
    (.hyp (h (show SetLanguage.emptySet ∈ SetLanguage.ZF from .emptySet)))

theorem weaken_consistency {S T : Theory} (sub : S ⊆ T) :
    Consistent T → Consistent S := fun h => h.mono sub

theorem add_false_of_proof {T : Theory} {φ : Sentence} (d : Derives T φ) :
    Derives (T ∪ {φ.neg}) .bot :=
  .impE (.hyp (Or.inr rfl)) (.weaken Set.subset_union_left d)

theorem add_true_of_refutation {T : Theory} {φ : Sentence} (d : Derives T φ.neg) :
    Derives (T ∪ {φ}) .bot :=
  .impE (.weaken Set.subset_union_left d) (.hyp (Or.inr rfl))

/-- The conditional assembly theorem requires neither a model nor a cardinal. -/
theorem assemble {T : Theory} {φ : Sentence}
    (hpos : Consistent (T ∪ {φ})) (hneg : Consistent (T ∪ {φ.neg})) :
    (¬ Derives T φ) ∧ (¬ Derives T φ.neg) :=
  ⟨fun d => closed_consistency hneg (add_false_of_proof d),
   fun d => closed_consistency hpos (add_true_of_refutation d)⟩

theorem consistent_add_iff {T : Theory} (h : SetLanguage.ZF ⊆ T) (φ : Sentence) :
    Consistent (T ∪ {φ}) ↔ ¬ Derives T φ.neg := by
  rw [consistent_iff_closed_of_ZF (h.trans Set.subset_union_left)]
  refine ⟨fun H d => H (add_true_of_refutation d), fun H d => H (.impI ?_)⟩
  simpa only [Set.union_singleton] using d

theorem consistent_add_neg_iff {T : Theory} (h : SetLanguage.ZF ⊆ T) (φ : Sentence) :
    Consistent (T ∪ {φ.neg}) ↔ ¬ Derives T φ := by
  rw [consistent_iff_closed_of_ZF (h.trans Set.subset_union_left)]
  refine ⟨fun H d => H (add_false_of_proof d), fun H d => H (.classical ?_)⟩
  simpa only [Set.union_singleton] using d

/-- This sentence is true on the empty domain and false on all nonempty domains. -/
def emptyOnly : Sentence := .all .bot

theorem zero_variables_insufficient :
    (¬ Derives ({emptyOnly} : Theory) .bot) ∧ ¬ Consistent {emptyOnly} := by
  constructor
  · intro d
    apply d.sound (fun _ _ : Empty => False) Fin.elim0
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact fun x : Empty => x.elim
  · intro h
    apply h 1
    have d : Derives (({emptyOnly} : Theory).at 1) (.all .bot) :=
      .hyp ⟨emptyOnly, rfl, rfl⟩
    exact Derives.allE (0 : Fin 1) d

end Erdos1167.Certificate
