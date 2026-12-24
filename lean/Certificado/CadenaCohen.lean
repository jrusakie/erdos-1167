import Certificado.Anticadenas

/-! The κ⁺ chain condition and internal maximal antichains. -/
namespace Puente.Cohen
noncomputable section
variable {M X A : Type} [SetModel M] [Cod M X] [Small M X] [Cod M A] {k : Ic M}

def Anti (s : Cohen k X → Prop) := ∀ p, s p → ∀ q, s q → Compatible p q → p = q

theorem cc (a : k.Inacc) {s : Cohen k X → Prop} (d : Df M s) (h : Anti s) :
    num M s ≤ k := by
  by_contra! e
  have high := a.uncountable.trans k.lt_succ
  let R (b : k.V) (p : Cohen k X) := s p ∧ num M p.val = Ic.card b.val.val
  have dR : Df M (fun z : k.V × Cohen k X => R z.1 z.2) := by unfold R; fun_prop
  have ex : ∃ b, k.succ ≤ num M (R b) := by
    by_contra! sm
    refine e.not_ge (Ic.lt_succ_iff.mp
      (num_cover_lt high (p := fun _ => True) (by fun_prop) d dR
        ((num_all.trans (Ic.mk_V _)).trans_lt (k.lt_succ.trans_eq
          (Ic.regular_next a.inf).eq.symm)) (fun b _ => sm b) ?_))
    intro p hp
    exact ⟨⟨(num M p.val).val,p.property.1⟩,trivial,hp,(Ic.card_set _).symm⟩
  obtain ⟨b,w⟩ := ex
  have : Fact (Df M (R b)) := ⟨dR.sec b⟩
  rw [num_sub] at w
  obtain ⟨f,df,j⟩ := Ic.mk_le.mp ((Ic.mk_V _).trans_le w)
  have z := max_lt a.uncountable ((Ic.mem_iff b.val.property k).mp b.property)
  obtain ⟨x,y,l,u⟩ := triangle (le_max_left _ _)
    (((a.limit _ z).trans k.lt_succ).trans_eq (Ic.mk_V _).symm)
    (f := fun i => (f i).val) (by fun_prop)
    (fun i => (f i).property.2.trans_le (le_max_right _ _))
  exact l.ne (j (Subtype.ext (h _ (f x).property.1 _ (f y).property.1 u)))

def Front (D : Cohen k X → Prop) (s : Fn M (Cohen k X) Prop) :=
  Anti s ∧ (∀ p, s p → D p) ∧ ∀ p, D p → ∃ q, s q ∧ Compatible p q

theorem front {D : Cohen k X → Prop} (d : Df M D) : ∃ s, Front (M := M) D s := by
  obtain ⟨lt,w⟩ := exists_WO (M := M) (α := Cohen k X)
  have dw := w.df
  let R (p : Cohen k X) (s : Fn M (Cohen k X) Prop) :=
    D p ∧ ∀ q, lt q p → s q → ¬Compatible q p
  obtain ⟨s,h⟩ := w.history False (R := fun p s b => b ↔ R p s) (by unfold R; fun_prop)
    (by
      intro p f g e b u
      exact u.trans (and_congr_right fun _ => forall_congr' fun q =>
        forall_congr' fun l => by rw [e q l]))
    (fun p f _ => ⟨R p f,Iff.rfl⟩)
  refine ⟨s,?_,fun p hp => ((h p).mp hp).1,?_⟩
  · intro p hp q hq m
    rcases w.tri p q with l|l|l
    · exact (((h q).mp hq).2 _ l hp m).elim
    · exact l
    exact (((h p).mp hp).2 _ l hq m.symm).elim
  · intro p dp
    by_cases v : ∃ q, s q ∧ Compatible p q
    · exact v
    exact ⟨p,(h _).mpr ⟨dp,fun q _ o t => v ⟨q,o,t.symm⟩⟩,compatible _⟩

end
end Puente.Cohen
