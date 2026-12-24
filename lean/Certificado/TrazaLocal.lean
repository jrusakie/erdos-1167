import Certificado.AritmeticaSCH

/-! A bounded transitive support and one-way transfer of cardinal
inequalities. No closure of the support beyond the indicated powers. -/
namespace Puente
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k l : Ic M} {x y : M}

theorem Supports.measure (h : Supports k (El x)) :
    ∃ D : Filter (El (pow x)), Normal k D Extract.elts := by
  obtain ⟨D,s⟩ := h
  let f (z : Fn M (El x) Prop) : El (pow x) :=
    ⟨compr z,mem_pow.mpr fun _ e => by
      obtain ⟨a,rfl,_⟩ := (mem_compr z.df).mp e
      exact a.property⟩
  have df : Df M f := by unfold f; fun_prop
  have m (z : Fn M (El x) Prop) (b : El x) : Extract.elts (f z) b ↔ z b := cd_mem_compr z.df
  refine ⟨Filter.map f D,s.toUltra.map df,by unfold Extract.elts; fun_prop,
    s.small.mono fun z l => (num_eq (m z)).trans_lt l,
    fun b => (s.fine b).mono fun z a => (m z b).mpr a,?_⟩
  intro p d g
  have e := s.diag (fun b z => p b (f z))
    (d.comp (f := fun z : El x × Fn M (El x) Prop => (z.1,f z.2)) (by fun_prop)) g
  exact e.mono fun z l b t => l b ((m z b).mp t)

namespace Sky
variable {t : Sky k}

theorem pi_le (s x : M) : Ic.card (pi s x) ≤ Ic.card (pick x (fun a => a ε s)) := by
  have d : Df M (fun a => a ε s) := by fun_prop
  let f (z : El (pick x fun a => a ε s)) : El (pi s x) :=
    ⟨pi s z.val,into ((mem_pick d).mp z.property).2 ((mem_pick d).mp z.property).1⟩
  refine Ic.card_le.mpr (Emb.of_surj (g := f) (by unfold f; fun_prop) fun z => ?_)
  obtain ⟨a,h,l,e⟩ := Trace.mem.mp z.property
  exact ⟨⟨a,(mem_pick d).mpr ⟨h,l⟩⟩,Subtype.ext e.symm⟩

theorem shrink (t : Sky k) (x : M) : ∀ᶠ s in t.D, Ic.card (pi s.val x) < k := by
  filter_upwards [t.u.small] with s l
  rw [Extract.size] at l
  exact (pi_le _ _).trans_lt ((incl.card
    (show incl (pick x fun a => a ε s.val) s.val from fun _ m =>
      ((mem_pick (by fun_prop : Df M (fun a => a ε s.val))).mp m).2)).trans_lt l)

theorem carries (hy : y ε t.Y) (l : Ic.card x ≤ Ic.card y) :
    ∀ᶠ s in t.D, Ic.card (pi s.val x) ≤ Ic.card (pi s.val y) := by
  obtain ⟨f,d,i⟩ := Ic.card_le.mp l
  have g : ∀ᶠ s in t.D, ∀ b, b ε s.val → ∀ a : El x, a.val = b → (f a).val ε s.val := by
    refine t.diag _ (by fun_prop) fun b _ => ?_
    by_cases h : b ε x
    · refine (t.fine (t.trans hy (f ⟨b,h⟩).property)).mono fun s e a w => ?_
      rw [show a = (⟨b,h⟩ : El x) from Subtype.ext w]
      exact e
    · exact Eventually.of_forall fun _ a w => (h (w ▸ a.property)).elim
  filter_upwards [g,count hy] with s h m
  have u : Df M (fun z => z ε s.val) := by fun_prop
  let a (z : El (pick x fun b => b ε s.val)) : El x := ⟨z.val,((mem_pick u).mp z.property).1⟩
  let v (z : El (pick x fun b => b ε s.val)) : El (pick y fun b => b ε s.val) :=
    ⟨(f (a z)).val,(mem_pick u).mpr ⟨(f (a z)).property,h _ ((mem_pick u).mp z.property).2 _ rfl⟩⟩
  refine (pi_le _ _).trans ((Ic.card_le.mpr ⟨v,by unfold v a; fun_prop,?_⟩).trans m)
  intro b c e
  have w : f (a b) = f (a c) := Subtype.ext (congrArg (fun z : El (pick y fun b => b ε s.val) => z.val) e)
  exact Subtype.ext (congrArg (fun z : El x => z.val) (i w))

theorem carries_pow (hx : pow x ε t.Y) (hy : y ε t.Y) (l : (Ic.card x).exp ≤ Ic.card y) :
    ∀ᶠ s in t.D, (Ic.card (pi s.val x)).exp ≤ Ic.card (pi s.val y) := by
  rw [Ic.exp_eq] at l
  filter_upwards [t.power hx,carries hy l] with s e h
  rwa [Ic.exp_eq,← e]

end Sky
end
end Puente
