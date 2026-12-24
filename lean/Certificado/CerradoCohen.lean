import Certificado.UnirCohen

/-! Simultaneous generic decisions for fewer than κ dense sets. -/
namespace Puente.Cohen
open OAI.PartitionConsistency.ForcingQuotient Tables
noncomputable section
variable {M X J S : Type} [SetModel M] [Cod M X] [Small M X] {k : Ic M}
  [Cod M J] [Small M J] [Cod M S] [Small M S]

theorem closure (a : k.Inacc) (l : Ic.mk M J < k) {R : J → Cohen k X → Prop}
    (d : Df M (fun z : J × Cohen k X => R z.1 z.2))
    (h : ∀ i p, ∃ q, q ≤ p ∧ R i q) (p : Cohen k X) :
    ∃ q, q ≤ p ∧ ∀ i, ∃ r, q ≤ r ∧ R i r := by
  obtain ⟨lt,w⟩ := exists_WO (M := M) (α := J)
  have ex (i : J) (f : Fn M J (Cohen k X)) (u : ∀ j, lt j i → f j ≤ p ∧ R j (f j))
      (v : ∀ j, lt j i → ∀ t, lt t j → f j ≤ f t) :
      ∃ q, (q ≤ p ∧ R i q) ∧ ∀ j, lt j i → q ≤ f j := by
    have dd := w.df' (f := fun x : J => x) (g := fun _ => i) (by fun_prop) (by fun_prop)
    obtain ⟨b,hb,m⟩ := lower a dd ((num_le dd).trans_lt l) f.df (by
      intro j x t y
      rcases w.tri j t with q|rfl|q
      · exact common (v t y j q) le_rfl
      · exact compatible _
      exact common le_rfl (v j x t q)) (fun j e => (u _ e).1)
    obtain ⟨q,r,g⟩ := h i b
    exact ⟨q,⟨r.trans hb,g⟩,fun j e => r.trans (m _ e)⟩
  obtain ⟨f,u,v⟩ := w.chain p (Q := fun i q => q ≤ p ∧ R i q) (r := fun s t => t ≤ s)
    (by fun_prop) (by fun_prop) ex
  obtain ⟨b,hb,m⟩ := lower a (p := p) (s := fun _ => True) (by fun_prop)
    (num_all.trans_lt l) f.df (by
      intro j _ t _
      rcases w.tri j t with q|rfl|q
      · exact common (v t _ q) le_rfl
      · exact compatible _
      exact common le_rfl (v j _ q)) (fun j _ => (u j).1)
  exact ⟨b,hb,fun i => ⟨f i,m i trivial,(u i).2⟩⟩

variable (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)]

theorem simultaneous (a : k.Inacc) (l : Ic.mk M J < k)
    {R : J → Cohen k X → Prop} (d : Df M (fun z : J × Cohen k X => R z.1 z.2))
    (h : ∀ i p, ∃ q, q ≤ p ∧ R i q) :
    ∃ q, Gm G q ∧ ∀ i, ∃ r, q ≤ r ∧ R i r :=
  g.out.meet (fun q => ∀ i, ∃ r, q ≤ r ∧ R i r) (by fun_prop) (closure a l d h)

theorem old [Countable M] (a : k.Inacc) (l : Ic.mk M J < k)
    (F : New M G J S) : Df M (fun i => dn (F (up i))) := by
  obtain ⟨_,_,T,_,_,_,z⟩ := onto F
  let D (i : J) (p : Cohen k X) := ∃ s, T.data (i,s,p)
  have df : Df M (fun z : J × Cohen k X => D z.1 z.2) := by
    exact Df.ex (T.df.comp (f := fun z : (J × Cohen k X) × S => (z.1.1,z.2,z.1.2)) (by fun_prop))
  obtain ⟨q,hq,w⟩ := simultaneous G a l df (fun i => (T.row i).dense)
  have dv := T.df.comp (f := fun z : J × S => (z.1,z.2,q)) (by fun_prop)
  obtain ⟨f,d,u⟩ := choice dv (R := fun i s => (T.row i).forces q s) (by
    intro i
    obtain ⟨r,b,s,m⟩ := w i
    exact ⟨s,(T.row i).mono b m⟩)
  exact d.congr fun i => ((z _ _).mp ⟨q,hq,u i⟩).symm

end
end Puente.Cohen
