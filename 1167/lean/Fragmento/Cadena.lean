import Certificado.Contraejemplo

/-!
Antichains and preservation above the chain-condition threshold.
Use a *new* surjection onto the potentially collapsed set. For each
of its arguments a ground row has only a bounded set of possible
values. The names table is uniform in the argument.
-/
namespace Puente.Bounded
open Tables OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M P A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {k r : Ic M}

def Anti (s : P → Prop) := ∀ p, s p → ∀ q, s q → ∀ u, u ≤ p → u ≤ q → p = q

def Chain (k : Ic M) (P : Type) [Cod M P] [Small M P] [Preorder P] :=
  ∀ s : P → Prop, Df M s → Anti s → num M s ≤ k

namespace Chain
omit [DfOrder M P] in
theorem choices [Nonempty P] (h : Chain k P) {S : A → P → Prop}
    (d : Df M (fun z : A × P => S z.1 z.2))
    (e : ∀ a b p q, S a p → S b q → ∀ u, u ≤ p → u ≤ q → a = b) :
    num M (fun a => ∃ p, S a p) ≤ k := by
  obtain ⟨f,df,hf⟩ := choose_part (Df.ex d) d (fun _ x => x)
  let t (p : P) := ∃ a, S a (f a) ∧ p = f a
  have dt : Df M t := by unfold t; fun_prop
  have v : Anti t := by
    rintro _ ⟨a,g,rfl⟩ _ ⟨b,w,rfl⟩ u l m
    exact congrArg f (e _ _ _ _ g w u l m)
  refine (num_inj (Df.ex d) dt df (fun a m => ⟨a,hf a m,rfl⟩) ?_).trans (h t dt v)
  intro a u b z j
  exact e _ _ _ _ (hf a u) (hf b z) (f a) le_rfl j.le

theorem preserve [Countable M] (h : Chain k P) (i : Ic.omega M ≤ k)
    (l : k < r) (G : GenericFilter P) [Fact (Gen M G)] : NoFold G r := by
  intro B _ _ sm
  apply Ic.mk_lt.mpr
  intro m
  have ne : Nonempty (Ck M G r.V) := ⟨up (r.V_pos (i.trans l.le)).some⟩
  obtain ⟨f,df,hf⟩ := m.surj
  obtain ⟨_,p,T,_,_,_,z⟩ := onto (G := G) (X := B) (S := r.V) ⟨f,df⟩
  have : Nonempty P := ⟨p⟩
  let R (b : B) (a : r.V) := ∃ p, T.data (b,a,p)
  have d : Df M (fun z : B × r.V => R z.1 z.2) := Df.ex (T.df.comp
    (f := fun z : (B × r.V) × P => (z.1.1,z.1.2,z.2)) (by fun_prop))
  have e (b : B) : num M (R b) ≤ k := by
    refine h.choices (S := fun a p => T.data (b,a,p)) (T.df.comp
      (f := fun z : r.V × P => (b,z.1,z.2)) (by fun_prop)) ?_
    intro a y p q v w u g l
    exact (T.row b).func ((T.row b).mono g v) ((T.row b).mono l w)
  have a : num M (fun _ : r.V => True) ≤ max k (Ic.mk M B) := by
    refine num_cover (i.trans (le_max_left _ _)) (p := fun _ => True) (by fun_prop)
      (by fun_prop) d (num_all.trans_le (le_max_right _ _))
      (fun b _ => (e b).trans (le_max_left _ _)) ?_
    intro x _
    obtain ⟨b,hb⟩ := hf (up x)
    obtain ⟨u,_,w⟩ := (z (dn b) x).mpr (congrArg dn hb.symm)
    exact ⟨_,trivial,_,w⟩
  rw [num_all,Ic.mk_V] at a
  exact (max_lt l sm).not_ge a

theorem strict [Countable M] (h : Chain k P) (i : Ic.omega M ≤ k) (l : k < r)
    (G : GenericFilter P) [Fact (Gen M G)] {b : Ic M} (e : b < r) :
    target G b < target G r := h.preserve i l G _ ((Ic.mk_V _).trans_lt e)

theorem cohen {X : Type} [Cod M X] [Small M X] (a : k.Inacc) :
    Chain k (Cohen k X) := by
  intro s d h
  refine Cohen.cc a d fun p hp q hq t => ?_
  obtain ⟨u,l,m⟩ := t.extend a.uncountable
  exact h p hp q hq u l m

end Chain
end
end Puente.Bounded

