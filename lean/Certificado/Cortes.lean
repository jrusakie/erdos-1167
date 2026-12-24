import Certificado.Admisible

/-! Cutting at a stem point and replacing everything strictly below it. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M}
  {c : Sequence k χ} {e a b : Point k} {p q w : Raw k}

def cut (a : Point k) (p : Raw k) : Raw k :=
  (⟨fun x => p.1 x ∧ x < a,by fun_prop⟩,⟨fun x => p.2 x ∧ x < a,by fun_prop⟩)

@[fun_prop] theorem df_cut {x : A → Point k} {f : A → Raw k} (dx : Df M x) (df : Df M f) :
    Df M (fun z => cut (x z) (f z)) := by unfold cut; apply Df.pair <;> apply Df.lam <;> fun_prop

theorem Adm.cut (h : c.Adm e p) (m : p.1 a) : c.Adm a (Sequence.cut a p) := by
  refine ⟨h.fin.mono (fun _ g => g.1),fun _ g => ⟨h.sub _ g.1,g.2⟩,fun _ g => g.2,
    (h.at_stem a m).inter (c.lt_big a),?_,?_⟩
  · intro b g
    exact ((h.at_stem _ g.1).inter (c.lt_big b)).mono (by fun_prop)
      fun _ l => ⟨l.1,l.2.trans g.2⟩
  intro x l n
  obtain ⟨b,⟨r,t,s⟩,u⟩ := h.rank x l.1 (fun m => n ⟨m,l.2⟩)
  have f := s a m l.2
  refine ⟨b,⟨?_,t,fun _ k => s _ k.1⟩,u⟩
  exact f.eq_or_lt.imp_right fun y => ⟨r.resolve_left (y.trans (h.below m)).ne,y⟩

theorem cut_mono (a : Point k) (l : p ≼ q) : cut a p ≼ cut a q :=
  ⟨fun _ h => ⟨l.1 _ h.1,h.2⟩,fun _ h => ⟨l.2 _ h.1,h.2⟩⟩

theorem cut_cut (l : a < b) (p : Raw k) : cut a (cut b p) = cut a p := by
  refine Prod.ext (Fn.ext (funext fun x => propext ?_)) (Fn.ext (funext fun x => propext ?_))
  all_goals exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans l⟩,h.2⟩⟩

def replaceBelow (a : Point k) (w p : Raw k) : Raw k :=
  (⟨fun x => w.1 x ∨ (p.1 x ∧ a ≤ x),by fun_prop⟩,
   ⟨fun x => w.2 x ∨ (p.2 x ∧ a ≤ x),by fun_prop⟩)

theorem Adm.replace (h : c.Adm e p) (m : p.1 a) (g : c.Adm a w) :
    c.Adm e (replaceBelow a w p) := by
  have sub : ∀ b, w.1 b → b < a := fun _ l => g.below l
  have high (x : Point k) (l : a < x) (v : c.Big x p.2) : c.Big x (replaceBelow a w p).2 :=
    (v.inter (c.tail_big l)).mono (by fun_prop) fun _ q => Or.inr ⟨q.1,q.2.le⟩
  refine ⟨g.fin.or (by fun_prop) (h.fin.mono fun _ q => q.1),?_,?_,high _ (h.below m) h.big,?_,?_⟩
  · rintro x (l|l)
    · exact Or.inl (g.sub _ l)
    · exact Or.inr ⟨h.sub _ l.1,l.2⟩
  · rintro x (l|l)
    · exact (g.lt _ l).trans (h.below m)
    · exact h.lt _ l.1
  · rintro b (l|⟨l,ll⟩)
    · exact (g.at_stem _ l).mono (by fun_prop) fun _ t => Or.inl t
    rcases ll.eq_or_lt with rfl|l'
    · exact g.big.mono (by fun_prop) fun _ t => Or.inl t
    · exact high _ l' (h.at_stem _ l)
  · rintro x (l|⟨l,r⟩) n
    · obtain ⟨b,⟨s,t,z⟩,u⟩ := g.rank x l (fun j => n (Or.inl j))
      have f : b ≤ a := s.elim Eq.le fun j => (sub b j).le
      refine ⟨b,⟨Or.inr ?_,t,?_⟩,u⟩
      · rcases s with rfl|s
        · exact Or.inr ⟨m,le_rfl⟩
        · exact Or.inl s
      rintro y (j|j) v
      · exact z _ j v
      exact f.trans j.2
    · obtain ⟨b,⟨s,t,z⟩,u⟩ := h.rank x l (fun j => n (Or.inr ⟨j,r⟩))
      refine ⟨b,⟨s.imp_right (fun k => Or.inr ⟨k,r.trans t.le⟩),t,?_⟩,u⟩
      rintro y (j|j) v
      · exact ((r.trans_lt v).asymm (sub _ j)).elim
      exact z y j.1 v

theorem replace_refines (l : w ≼ cut a p) : replaceBelow a w p ≼ p := by
  constructor
  · intro x g
    rcases lt_or_ge x a with h|h
    · exact Or.inl (l.1 _ ⟨g,h⟩)
    · exact Or.inr ⟨g,h⟩
  · rintro x (h|h)
    · exact (l.2 _ h).1
    exact h.1

end
end Puente.Mag.Sequence
