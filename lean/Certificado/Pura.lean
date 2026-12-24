import Certificado.Contraccion

/-! Decisions by lower parts on a uniform measure-one set. We minimize
over an internally coded set of points of a finite stem. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S : Type} [SetModel M] [Cod M S] [Small M S]
  {k χ : Ic M} {c : Sequence k χ} {e a b : Point k}
  {t : Code k S} {w p : Raw k}

variable (c) in
def Pure (e : Point k) (t : Code k S) (B : Sub k) :=
  c.Big e B ∧ ∀ a, a < e → ∀ w, c.Adm a w →
    ∃ r, c.Adm a r ∧ r ≼ w ∧ ∃ s, t (c.stem e a r B,s)

@[fun_prop] theorem df_pure {A : Type} [Cod M A] {x : A → Point k} {r : A → Code k S}
    {f : A → Sub k} (dx : Df M x) (dr : Df M r) (df : Df M f) :
    Df M (fun z => c.Pure (x z) (r z) (f z)) := by unfold Pure; fun_prop

theorem Name.pure (h : c.Name e t) (sm : (∃ i, c.Active e i) → Ic.mk M S < width e) :
    ∃ B, c.Pure e t B := by
  obtain ⟨A,u,f⟩ := h.uniform
  obtain ⟨B,m,g⟩ := h.barrier sm
  refine ⟨A,u,?_⟩
  intro a l w v
  obtain ⟨p,hp,r,s,vs⟩ := h.dense _ (v.stem l m)
  obtain ⟨ha,low,top⟩ := from_stem v r
  let Good (x : Point k) := a ≤ x ∧ p.1 x ∧ ∃ s, c.Decides e t x (cut x p) s
  have ex : ∃ x, Good x := by
    obtain ⟨x,hx,max⟩ := Fnt.max p.1.df hp.fin ⟨a,ha⟩
    exact ⟨x,max _ ha,hx,s,p.2,hp.big,h.mono _ hp _
      ((hp.cut hx).stem (hp.below hx) hp.big) (hp.at_max hx max) _ vs⟩
  obtain ⟨x,⟨ax,hx,y,dy⟩,least⟩ := IWO.min (M := M) (by unfold Good; fun_prop) ex
  rcases ax.eq_or_lt with rfl|ax
  · exact ⟨_,hp.cut ha,low,y,f _ l _ (hp.cut ha) y dy⟩
  obtain ⟨b,⟨hb,bx⟩,last⟩ := Fnt.max (s := fun b => p.1 b ∧ b < x) (by fun_prop)
    (hp.fin.mono fun _ v => v.1) ⟨a,ha,ax⟩
  have d : c.Advance e t b (cut b p) x y := by
    have e := (hp.cut hx).at_max (a := b) ⟨hb,bx⟩ last
    rw [cut_cut bx] at e
    let T := (cut x p).2
    have tg : c.Big x T := (hp.cut hx).big
    exact ⟨T,bx,tg,dy.mono h (hp.below hx) (hp.cut hx) ((hp.cut hb).stem bx tg) e⟩
  have q := g _ (top _ (hp.sub _ hx) ax).1 _ bx _ (hp.cut hb) ⟨y,d⟩
  exact (bx.not_ge (least _ ⟨last _ ⟨ha,ax⟩,hb,q⟩)).elim

omit [Small M S] in
theorem Pure.shrink {B C : Sub k} (p : c.Pure e t B) (h : c.Name e t)
    (m : c.Big e C) (l : ∀ x, C x → B x) : c.Pure e t C := by
  refine ⟨m,?_⟩
  intro a g w v
  obtain ⟨q,hq,r,s,u⟩ := p.2 a g w v
  exact ⟨q,hq,r,s,h.mono _ (hq.stem g p.1) _ (hq.stem g m)
    (stem_mono _ _ _ (.refl _) fun x b _ => l x b) _ u⟩

end
end Puente.Mag.Sequence
