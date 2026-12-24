import Certificado.Cortes

/-! A lower condition, one point, and a measure-one upper set. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M}
  (c : Sequence k χ) {e a b : Point k} {p q w : Raw k} {B C : Sub k}

def stem (e a : Point k) (p : Raw k) (B : Sub k) : Raw k :=
  (⟨fun x => p.1 x ∨ x = a,by fun_prop⟩,
   ⟨fun x => p.2 x ∨ x = a ∨ (a < x ∧ x < e ∧ B x ∧ c.Active e (c.o x)),by fun_prop⟩)

@[fun_prop] theorem df_stem {x y : A → Point k} {f : A → Raw k} {g : A → Sub k}
    (dx : Df M x) (dy : Df M y) (df : Df M f) (dg : Df M g) :
    Df M (fun z => c.stem (x z) (y z) (f z) (g z)) := by
  unfold stem; apply Df.pair <;> apply Df.lam <;> fun_prop

variable {c}

theorem Adm.stem (h : c.Adm a p) (l : a < e) (g : c.Big e B) :
    c.Adm e (c.stem e a p B) := by
  refine ⟨h.fin.cons a,?_,?_,?_,?_,?_⟩
  · rintro b (s|rfl)
    · exact Or.inl (h.sub _ s)
    · exact Or.inr (Or.inl rfl)
  · rintro x (s|rfl|v)
    · exact (h.lt _ s).trans l
    · exact l
    exact v.2.1
  · exact ((c.tail_big l).inter ((c.lt_big e).inter (g.inter (c.rank_big e)))).mono
      (by fun_prop) fun _ u => Or.inr (Or.inr u)
  · rintro b (s|rfl)
    · exact (h.at_stem _ s).mono (by fun_prop) fun _ u => Or.inl u
    · exact h.big.mono (by fun_prop) fun _ u => Or.inl u
  · rintro x (s|rfl|v) n
    · obtain ⟨b,⟨j,t,r⟩,u⟩ := h.rank x s (fun m => n (Or.inl m))
      refine ⟨b,⟨Or.inr j.symm,t,?_⟩,u⟩
      rintro y (m|rfl) hxy
      · exact r _ m hxy
      exact j.elim Eq.le fun z => (h.below z).le
    · exact (n (Or.inr rfl)).elim
    · refine ⟨e,⟨Or.inl rfl,v.2.1,?_⟩,v.2.2.2⟩
      rintro y (m|rfl) hxy
      · exact ((v.1.trans hxy).asymm (h.below m)).elim
      exact (v.1.asymm hxy).elim

theorem stem_mono (e a : Point k) (c : Sequence k χ) (l : q ≼ p)
    (h : ∀ x, C x → a < x → B x) : c.stem e a q C ≼ c.stem e a p B := by
  refine ⟨fun x g => g.imp_left (l.1 _),?_⟩
  rintro x (m|m|m)
  · exact Or.inl (l.2 _ m)
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr ⟨m.1,m.2.1,h _ m.2.2.1 m.1,m.2.2.2⟩)

theorem to_stem (ma : p.1 a) (l : cut a p ≼ w)
    (h : ∀ x, p.2 x → a < x → x < e ∧ B x ∧ c.Active e (c.o x)) : p ≼ c.stem e a w B := by
  refine ⟨fun x g => g.elim (fun m => (l.1 _ m).1) (fun u => u.symm ▸ ma),?_⟩
  intro x g
  rcases lt_trichotomy x a with u|u|u
  · exact Or.inl (l.2 _ ⟨g,u⟩)
  · exact Or.inr (Or.inl u)
  exact Or.inr (Or.inr ⟨u,h _ g u⟩)

theorem from_stem (h : c.Adm a w) (l : p ≼ c.stem e a w B) :
    p.1 a ∧ cut a p ≼ w ∧ ∀ x, p.2 x → a < x → B x ∧ c.Active e (c.o x) := by
  refine ⟨l.1 _ (Or.inr rfl),⟨fun _ g => ⟨l.1 _ (Or.inl g),h.below g⟩,?_⟩,?_⟩
  · intro x g
    rcases l.2 _ g.1 with s|r|v
    · exact s
    · exact (g.2.ne r).elim
    exact (g.2.asymm v.1).elim
  intro x g t
  rcases l.2 _ g with m|r|v
  · exact (t.asymm (h.lt _ m)).elim
  · exact (t.ne' r).elim
  exact v.2.2

theorem Adm.at_max (h : c.Adm e p) (m : p.1 a) (g : ∀ y, p.1 y → y ≤ a) :
    c.stem e a (Sequence.cut a p) p.2 ≼ p := by
  refine ⟨fun y l => (g y l).lt_or_eq.imp_left (fun f => ⟨l,f⟩),?_⟩
  rintro x (l|rfl|v)
  · exact l.1
  · exact h.sub _ m
  exact v.2.2.1

theorem replace_stem (h : c.Adm e p) (g : c.Adm a w) (m : p.1 a)
    (r : ∀ x, p.2 x → a < x → B x ∧ c.Active e (c.o x)) :
    replaceBelow a w p ≼ c.stem e a w B := by
  refine to_stem (Or.inr ⟨m,le_rfl⟩) ⟨fun _ l => ⟨Or.inl l,g.below l⟩,?_⟩ ?_
  · intro x l
    exact l.1.resolve_right (fun k => l.2.not_ge k.2)
  · rintro x (l|l) t
    · exact (t.asymm (g.lt _ l)).elim
    · exact ⟨h.lt _ l.1,r _ l.1 t⟩

end
end Puente.Mag.Sequence
