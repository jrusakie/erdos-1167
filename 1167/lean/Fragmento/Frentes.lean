import Fragmento.Cadena

/-! Maximal antichains relative to any predicate on any internal preorder. -/
namespace Puente.Bounded
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M P : Type} [SetModel M] [Cod M P] [Small M P] [Preorder P] [DfOrder M P]

def Front (D : P → Prop) (s : Fn M P Prop) :=
  Anti s ∧ (∀ p, s p → D p) ∧ ∀ p, D p → ∃ q, s q ∧ ∃ u, u ≤ p ∧ u ≤ q

theorem front {D : P → Prop} (d : Df M D) : ∃ s, Front (M := M) D s := by
  obtain ⟨lt,w⟩ := exists_WO (M := M) (α := P)
  have dw := w.df
  let R (p : P) (s : Fn M (P) Prop) :=
    D p ∧ ∀ q, lt q p → s q → ¬(∃ u, u ≤ q ∧ u ≤ p)
  obtain ⟨s,h⟩ := w.history False (R := fun p s b => b ↔ R p s) (by unfold R; fun_prop)
    (by
      intro p f g e b u
      exact u.trans (and_congr_right fun _ => forall_congr' fun q =>
        forall_congr' fun l => by rw [e q l]))
    (fun p f _ => ⟨R p f,Iff.rfl⟩)
  refine ⟨s,?_,fun p hp => ((h p).mp hp).1,?_⟩
  · intro p hp q hq u r t
    rcases w.tri p q with l|l|l
    · exact (((h q).mp hq).2 _ l hp ⟨u,r,t⟩).elim
    · exact l
    exact (((h p).mp hp).2 _ l hq ⟨u,t,r⟩).elim
  · intro p dp
    by_cases v : ∃ q, s q ∧ ∃ u, u ≤ p ∧ u ≤ q
    · exact v
    exact ⟨p,(h _).mpr ⟨dp,fun q _ o t => v ⟨q,o,⟨t.choose,t.choose_spec.2,t.choose_spec.1⟩⟩⟩,p,le_rfl,le_rfl⟩

theorem hit [Countable M] {G : GenericFilter P} [g : Fact (Gen M G)]
    {D : P → Prop} {s : Fn M P Prop} (h : Front D s)
    (mono : ∀ p q, q ≤ p → D p → D q) :
    (∃ p, Gm G p ∧ D p) ↔ ∃ p, Gm G p ∧ s p := by
  refine ⟨?_,fun ⟨p,m,u⟩ => ⟨p,m,h.2.1 p u⟩⟩
  rintro ⟨p,m,u⟩
  obtain ⟨_,v,_,q,l,w⟩ := g.out.below m (D := fun r => ∃ q, s q ∧ r ≤ q)
    (by fun_prop) (by
      intro q l
      obtain ⟨t,b,r,n,i⟩ := h.2.2 _ (mono _ _ l u)
      exact ⟨r,n,t,b,i⟩)
  exact ⟨q,v.up w,l⟩

end
end Puente.Bounded

