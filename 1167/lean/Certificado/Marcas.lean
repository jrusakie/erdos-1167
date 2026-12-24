import Certificado.NombresMag

/-!
For each rank we mark only its first occurrence above all lower ranks.
This gives a cofinal subsequence indexed by χ without ordinal exponentiation.
-/
namespace Puente.Mag.Sequence
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M} (c : Sequence k χ)
  {p q : Raw k} {a b : Point k} {i j : χ.V}

def Mark (p : Raw k) (i : χ.V) (a : Point k) :=
  p.1 a ∧ c.o a = i ∧ ∀ x, p.2 x → x < a → c.o x < i

@[fun_prop] theorem df_mark {p : A → Raw k} {i : A → χ.V} {a : A → Point k}
    (d : Df M p) (e : Df M i) (f : Df M a) :
    Df M (fun x => c.Mark (p x) (i x) (a x)) := by unfold Mark; fun_prop

variable {c}

theorem Mark.mono (h : c.Mark p i a) (l : q ≼ p) : c.Mark q i a :=
  ⟨l.1 _ h.1,h.2.1,fun _ e => h.2.2 _ (l.2 _ e)⟩

theorem Mark.lt_iff (hp : c.Adm (cap k) p) (h : c.Mark p i a) (g : c.Mark p j b) :
    a < b ↔ i < j := by
  constructor
  · intro l
    exact h.2.1.symm.trans_lt (g.2.2 _ (hp.sub _ h.1) l)
  intro l
  rcases lt_trichotomy a b with q|rfl|q
  · exact q
  · exact (l.ne (h.2.1.symm.trans g.2.1)).elim
  exact (l.asymm (g.2.1.symm.trans_lt (h.2.2 _ (hp.sub _ g.1) q))).elim

theorem Mark.unique (hp : c.Adm (cap k) p) (h : c.Mark p i a) (g : c.Mark p i b) : a = b :=
  le_antisymm (le_of_not_gt fun l => ((g.lt_iff hp h).mp l).false)
    (le_of_not_gt fun l => ((h.lt_iff hp g).mp l).false)

theorem Adm.mark (h : c.Adm (cap k) p) (i : χ.V) :
    ∃ q, c.Adm (cap k) q ∧ q ≼ p ∧ ∃ x, c.Mark q i x := by
  obtain ⟨b,t,f⟩ := IWO.min (M := M) (p := fun b => b = cap k ∨ p.1 b ∧ i ≤ c.o b)
    (by fun_prop) ⟨_,Or.inl rfl⟩
  have v (x) (g : p.1 x) (l : x < b) : c.o x < i :=
    lt_of_not_ge fun m => l.not_ge (f _ (Or.inr ⟨g,m⟩))
  by_cases r : c.Active b i
  · obtain ⟨x,q,hq,l,g,z,m,_,_,u⟩ := h.add_at (t.imp_right And.left) r r.n.valid.full
    refine ⟨q,hq,l,x,g,m,fun y a w => ?_⟩
    exact (hq.below_stem g a w fun y j _ d =>
      (v _ (((u y).mp j).resolve_right d.ne) (d.trans z)).trans_eq m.symm).trans_eq m
  have j := t.resolve_left (fun e => r (Or.inl e))
  have e := le_antisymm (le_of_not_gt (fun l => r (Or.inr l))) j.2
  exact ⟨p,h,.refl _,b,j.1,e,fun y a w =>
    (h.below_stem j.1 a w fun _ m _ d => (v _ m d).trans_eq e.symm).trans_eq e⟩

theorem Adm.high_mark (h : c.Adm (cap k) p) (l : b < cap k) :
    ∃ q, c.Adm (cap k) q ∧ q ≼ p ∧ ∃ x i, c.Mark q i x ∧ b < x := by
  have ex : ∃ i : χ.V, ∀ y, p.1 y → c.o y < i := by
    by_cases v : ∃ x, p.1 x
    · obtain ⟨x,hx⟩ := v
      obtain ⟨j,_,hj⟩ := Fnt.max (by fun_prop) (h.fin.image c.o.df) ⟨_,x,hx,rfl⟩
      obtain ⟨i,m⟩ := Ic.later c.high j
      exact ⟨i,fun y a => (hj _ ⟨y,a,rfl⟩).trans_lt m⟩
    exact ⟨(χ.V_pos c.high.le).some,fun _ a => (v ⟨_,a⟩).elim⟩
  obtain ⟨i,m⟩ := ex
  obtain ⟨x,q,hq,d,g,_,r,w,_,z⟩ := h.add_at (Or.inl rfl) (c.active_cap i)
    ((c.active_cap i).n.tail _ l)
  exact ⟨q,hq,d,x,i,⟨g,r,fun _ a u => (hq.below_stem g a u fun y j _ f =>
    (m _ (((z y).mp j).resolve_right f.ne)).trans_eq r.symm).trans_eq r⟩,w⟩

end
end Puente.Mag.Sequence
