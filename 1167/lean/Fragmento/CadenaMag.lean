import Fragmento.Cadena

/-!
The cut below the last point, including its lower reservoirs, is
part of the code. Agreeing just on an increasing list would not be
enough for the compatibility argument used here.
-/
namespace Puente.Mag.Sequence
open Puente.Bounded
noncomputable section
variable {M : Type} [SetModel M] {k χ : Ic M}

theorem chain (c : Sequence k χ) : Chain k c.Forcing := by
  intro s d a
  let R (x : k.V) (p : c.Forcing) := s p ∧ ∃ q : c.Forcing, q ≤ p ∧
    q.val.1 (inc x) ∧ ∀ y, q.val.1 y → y ≤ inc x
  have g : Df M (fun z : k.V × c.Forcing => R z.1 z.2) := by unfold R; fun_prop
  refine num_cover c.a.inf (p := fun _ => True) (by fun_prop) d g
    ((num_all.trans (Ic.mk_V _)).le) ?_ ?_
  · intro x _
    obtain ⟨f,df,hf⟩ := choose_part (g.sec x) (R := fun p (q : c.Forcing) =>
      q ≤ p ∧ q.val.1 (inc x) ∧ ∀ y, q.val.1 y → y ≤ inc x)
      (by fun_prop) (fun _ m => m.2)
    refine (num_inj (g.sec x) (q' := c.Adm (inc x)) (by fun_prop)
      (f := fun p => cut (inc x) (f p).val) (by fun_prop)
      (fun p m => (f p).property.cut (hf p m).2.1) ?_).trans (c.card_low (inc_lt x)).le
    intro p m r n eq
    obtain ⟨l,u,i⟩ := hf p m
    obtain ⟨j,v,b⟩ := hf r n
    let H : Sub k := ⟨fun z => (f p).val.2 z ∧ (f r).val.2 z,by fun_prop⟩
    have big : c.Big (cap k) H := (f p).property.big.inter (f r).property.big
    refine a p m.1 r n.1 ⟨_,((f p).property.cut u).stem (inc_lt x) big⟩ ?_ ?_
    · exact ((stem_mono _ _ _ (Refines.refl _) (C := H) (B := (f p).val.2)
        (fun _ h _ => h.1)).trans ((f p).property.at_max u i)).trans l
    change c.stem (cap k) (inc x) (cut (inc x) (f p).val) H ≼ r.val
    rw [eq]
    exact ((stem_mono _ _ _ (Refines.refl _) (C := H) (B := (f r).val.2)
      (fun _ h _ => h.2)).trans ((f r).property.at_max v b)).trans j
  intro p h
  have i := (χ.V_pos c.high.le).some
  obtain ⟨y,q,v,r,m,_⟩ := p.property.add_at (Or.inl rfl) (c.active_cap i)
    (c.active_cap i).n.valid.full
  obtain ⟨t,mt,mx⟩ := Fnt.max q.1.df v.fin ⟨y,m⟩
  obtain ⟨x,rfl⟩ := as_inc (v.below mt)
  exact ⟨x,trivial,h,⟨q,v⟩,r,mt,mx⟩

end
end Puente.Mag.Sequence

