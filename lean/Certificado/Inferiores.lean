import Certificado.Pura

/-! Regularity is preserved when a pure name is read below a point. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S A : Type} [SetModel M] [Cod M S] [Small M S] [Cod M A]
  {k χ : Ic M} (c : Sequence k χ) {e a b : Point k}
  {t : Code k S} {w p : Raw k} {B : Sub k}

def lowCode (e a : Point k) (B : Sub k) (t : Code k S) : Code k S :=
  ⟨fun z => t (c.stem e a z.1 B,z.2),by fun_prop⟩

@[fun_prop] theorem df_lowCode {x y : A → Point k} {f : A → Sub k} {g : A → Code k S}
    (dx : Df M x) (dy : Df M y) (df : Df M f) (dg : Df M g) :
    Df M (fun z => c.lowCode (x z) (y z) (f z) (g z)) := by
  unfold lowCode; apply Df.lam; fun_prop

variable {c}

theorem Pure.name (d : c.Pure e t B) (h : c.Name e t) (l : a < e) :
    c.Name a (c.lowCode e a B t) := by
  refine ⟨d.2 a l,?_,?_,?_⟩
  · intro p v q g r
    exact h.mono _ (v.stem l d.1) _ (g.stem l d.1) (stem_mono _ _ _ r fun _ f _ => f)
  · intro p v
    exact h.unique _ (v.stem l d.1)
  · intro p v s w
    refine h.close _ (v.stem l d.1) _ ?_
    intro q g r
    obtain ⟨ma,z,u⟩ := from_stem v r
    obtain ⟨y,f,t',r'⟩ := w _ (g.cut ma) z
    have j := g.replace ma f
    exact ⟨_,j,replace_refines t',h.mono _ (f.stem l d.1) _ j (replace_stem g f ma u) _ r'⟩

theorem Adm.nonempty_or_fixed (h : c.Adm e p) :
    (∃ q, c.Adm e q ∧ q ≼ p ∧ ∃ x, q.1 x) ∨ ∀ q, c.Adm e q → q ≼ p → p ≼ q := by
  by_cases a : ∃ x, p.1 x
  · exact Or.inl ⟨_,h,.refl _,a⟩
  by_cases b : ∃ i, c.Active e i
  · obtain ⟨i,r⟩ := b
    obtain ⟨x,q,hq,l,g,_⟩ := h.add_at (Or.inl rfl) r r.n.valid.full
    exact Or.inl ⟨_,hq,l,x,g⟩
  have v (x) (l : p.2 x) : False := b ⟨_,h.top l (fun y m => (a ⟨y,m⟩).elim)⟩
  exact Or.inr fun q g z =>
    ⟨fun _ j => (v _ (z.2 _ (g.sub _ j))).elim,fun _ j => (v _ j).elim⟩

end
end Puente.Mag.Sequence
