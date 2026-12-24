import Certificado.LecturaMag

/-! Eventual simultaneous safety. A stage may request any internally
small set of names, depending on the stage. -/
namespace Puente.Mag.Sequence
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M S I : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  {k χ : Ic M} {c : Sequence k χ} (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem eventual_tail {B : Sub k} (h : c.Big (cap k) B) :
    ∃ b : χ.V, ∀ i, b < i → ∀ a, Here G i a → Protected G a B := by
  obtain ⟨p,hp,u,v⟩ := g.out.meet (fun p => ∃ a : k.V, Safe p.val a B)
    (by unfold Safe; fun_prop) (by
      intro q
      obtain ⟨r,j,l,x,m⟩ := q.property.mark (χ.V_pos c.high.le).some
      obtain ⟨z,t,w⟩ := Fnt.max r.1.df j.fin ⟨_,m.1⟩
      obtain ⟨a,rfl⟩ := as_inc (j.below t)
      let H : Sub k := ⟨fun y => r.2 y ∧ B y,by fun_prop⟩
      have b : c.Big (cap k) H := j.big.inter h
      have d := (j.cut t).stem (inc_lt a) b
      refine ⟨⟨_,d⟩,(stem_mono _ _ _ (Refines.refl _) (C := H) (B := r.2)
        (fun _ f _ => f.1)).trans ((j.at_max t w).trans l),a,?_⟩
      rintro y (f|f|f) e
      · exact (e.asymm f.2).elim
      · exact (e.ne f.symm).elim
      exact f.2.2.1.2)
  obtain ⟨a,b,l,m⟩ := here_later G u
  refine ⟨b,?_⟩
  intro i e z t
  have r : inc u < inc z := m.trans ((l.lt t).mpr e)
  exact ⟨p,hp,fun _ w y => v _ w (r.trans y)⟩

theorem eventual_family {P : k.V → Point k → Prop}
    (d : Df M (fun z : k.V × Point k => P z.1 z.2)) (h : ∀ a, c.Big (cap k) (P a)) :
    ∃ b : χ.V, ∀ i, b < i → ∀ a, Here G i a →
      Protected G a ⟨P a,d.sec a⟩ := by
  let Q (x y : Point k) := ∀ a, inc a = x → P a y
  have dq : Df M (fun z : Point k × Point k => Q z.1 z.2) := by unfold Q; fun_prop
  have s (x) (l : x < cap k) : c.Big (cap k) (Q x) := by
    obtain ⟨a,rfl⟩ := as_inc l
    exact (h a).mono (dq.sec _) fun _ w _ e => (inc_inj e).symm ▸ w
  let B : Sub k := ⟨fun y => ∀ x, x < y → Q x y,by fun_prop⟩
  have HB : c.Big (cap k) B := c.diag_big dq s
  obtain ⟨b,m⟩ := eventual_tail G HB
  refine ⟨b,?_⟩
  intro i l a t
  obtain ⟨p,hp,w⟩ := m i l a t
  exact ⟨p,hp,fun _ f v => w _ f v _ v a rfl⟩

theorem Names.protect (N : Names c I S) {R : k.V → I → Prop}
    (d : Df M (fun z : k.V × I => R z.1 z.2)) (s : ∀ a, num M (R a) < k) :
    ∃ b : χ.V, ∀ i, b < i → ∀ a, Here G i a →
      ∀ x, R a x → Protected G a (N.guard x) := by
  let P (a : k.V) (t : Point k) := ∀ x, R a x → N.guard x t
  have w (a) : c.Big (cap k) (P a) :=
    big_shrink (d.sec a) (fun _ => (s a).trans_eq (cap_width k).symm)
      (B := fun i y => N.guard i y) (by fun_prop) fun i _ => (N.pure i).1
  obtain ⟨b,h⟩ := eventual_family G (P := P) (by unfold P; fun_prop) w
  refine ⟨b,?_⟩
  intro i z a g x l
  obtain ⟨q,hq,v⟩ := h _ z _ g
  exact ⟨q,hq,fun _ f t => v _ f t _ l⟩

end
end Puente.Mag.Sequence
