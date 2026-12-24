import Certificado.Remate

/-! Admissible shrinking and insertion. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M : Type} [SetModel M] {k χ : Ic M} {c : Sequence k χ}
  {e a b : Point k} {p q : Raw k} {i : χ.V}

theorem upper_stem {s : Sub k} (h : Fnt M s) (r : c.Active b i) :
    Likes (c.U b i) (fun x => ∀ y, s y → y < b → y < x) := by
  obtain ⟨d,l⟩ := r.n.valid.some r.n.lt
  obtain ⟨g,m,_,z⟩ := Fnt.bdd (s := fun x => s x ∧ x < b) (by fun_prop)
    (h.mono fun _ u => u.1) l fun _ u => u.2
  exact r.n.valid.mono (r.n.tail _ m) (by fun_prop)
    fun _ e y f t => (z y ⟨f,t⟩).trans_lt e

theorem shrink {s X : Sub k} (hs : Fnt M s) (m : ∀ x, s x → X x)
    (l : ∀ x, X x → x < e) (h : c.Big e X) (v : ∀ b, s b → c.Big b X) :
    ∃ q, c.Adm e q ∧ (∀ x, q.1 x ↔ s x) ∧ ∀ x, q.2 x → X x := by
  let B : Sub k := ⟨fun x => X x ∧ (s x ∨ ∃ b, Next e s x b ∧ c.Active b (c.o x)),
    by unfold Next; fun_prop⟩
  have sm (b : Point k) (t : b = e ∨ s b) : c.Big b B := by
    intro i r
    have q := (t.elim (fun f => f.symm ▸ h) (v b)) i r
    refine r.n.valid.mono (r.n.valid.inter (r.n.valid.inter q (upper_stem hs r))
      (r.n.valid.inter r.n.lt (c.rank_big b _ r))) B.df ?_
    rintro x ⟨⟨g,z⟩,w,u⟩
    exact ⟨g,Or.inr ⟨b,⟨t,w,fun y f r => le_of_not_gt fun d => r.asymm (z _ f d)⟩,u⟩⟩
  refine ⟨(s,B),⟨hs,fun x g => ⟨m x g,Or.inl g⟩,fun x g => l x g.1,sm _ (Or.inl rfl),
    fun _ g => sm _ (Or.inr g),fun _ g n => g.2.resolve_left n⟩,fun _ => Iff.rfl,fun _ g => g.1⟩

theorem Adm.insert (h : c.Adm e p) (m : p.2 a) (l : c.Big a p.2) :
    ∃ q, c.Adm e q ∧ q ≼ p ∧ ∀ x, q.1 x ↔ p.1 x ∨ x = a := by
  let s : Sub k := ⟨fun x => p.1 x ∨ x = a,by fun_prop⟩
  obtain ⟨q,g,z,t⟩ := shrink (s := s) (h.fin.cons a)
    (fun x f => f.elim (h.sub x) (fun d => d.symm ▸ m)) h.lt h.big
    (fun x f => f.elim (h.at_stem x) (fun d => d.symm ▸ l))
  exact ⟨q,g,⟨fun _ r => (z _).mpr (Or.inl r),t⟩,z⟩

theorem Adm.add_at (h : c.Adm e p) (v : b = e ∨ p.1 b) (r : c.Active b i)
    {H : Point k → Prop} (d : Likes (c.U b i) H) :
    ∃ y q, c.Adm e q ∧ q ≼ p ∧ q.1 y ∧ y < b ∧ c.o y = i ∧ H y ∧
      (∀ x, p.1 x → x < b → x < y) ∧ ∀ x, q.1 x ↔ p.1 x ∨ x = y := by
  have m : c.Big b p.2 := v.elim (fun g => g.symm ▸ h.big) (h.at_stem b)
  have f := r.n.valid
  obtain ⟨y,⟨u,t⟩,⟨s,w⟩,l,e⟩ := f.some (f.inter ((m.inter (m.reflect p.2.df)) _ r)
    (f.inter (f.inter d (upper_stem h.fin r)) (f.inter r.n.lt (c.rank _ _ r))))
  obtain ⟨q,g,b',z⟩ := h.insert u t
  exact ⟨y,q,g,b',(z _).mpr (Or.inr rfl),l,e,s,w,z⟩

end
end Puente.Mag.Sequence
