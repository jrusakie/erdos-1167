import Certificado.ColumnasCohen

/-! The mixed equality is reflected to an equality in the old
coordinates. In particular there is no restriction on the old
index j in this lemma. -/
namespace Puente.Cohen
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Cod M W] [Small M W]
  [LinearOrder W] {k : Ic M} {D E : Axes k X W} {Z R S : W → Prop}
  {y z w v : W} {t u : Triple W} {i j : k.V}

theorem mixed (p : Pattern R D) (q : Pattern S E) (h : Extends E D)
    (s : ∀ a, S a → R a) (a : ∀ x, Z x → S x) (m : S y) (n : S z)
    (b : Slot Z y z) (l : y < z) (g : Gap S y Z w) (r : Gap R y (add Z z) v)
    (c : Within (add Z y) t) (d : Within (add (add Z y) v) u)
    (e : E (move y w t) i = D (move v w u) j) :
    ∃ t', Within (add (add Z z) y) t' ∧ E t i = D t' j ∧ D u j = D (move y v t') j := by
  have wy := g.2.1
  have wz := wy.trans l
  have vy := r.2.1
  have vz := vy.trans l
  have yw := g.slot b.fresh
  have yv := r.slot (show ¬ add Z z y from fun e => e.elim l.ne b.fresh)
  have wv := yw.symm.trans (show Slot Z y v from fun _ f => yv _ (.inr f))
  have bw := b.insert (z := w) (.inl ⟨wy,wz⟩)
  have yc := yw.symm.insert (z := z) (.inr ⟨wz,l⟩)
  have dv := d.moved w
  have dw := dv.switch.moved z
  have e' := (h.move_one q (extend_add a g.1) m n bw (c.moved w) dv.switch).mp e
  have e'' := (h.shift q (extend_add a n) g.1 m yc
    ((c.moved w).mono (fun _ f => f.imp_right Or.inr)) dw.switch).mp e'
  rw [yw.symm.reset c,move_id] at e''
  refine ⟨_,dw.switch.moved y,e'',?_⟩
  have wv' := wv.insert (z := y) (.inr ⟨wy,vy⟩)
  have wv'' := wv'.insert (z := z) (.inr ⟨wz,vz⟩)
  have s0 : ∀ u, add (add Z y) z u → R u :=
    extend_add (extend_add (fun u f => s u (a u f)) (s y m)) (s z n)
  have old := (p.shift s0 (s _ g.1) r.1 wv''
    (dv.mono (fun _ e => e.imp_right Or.inr))
    (dw.switch.mono (fun _ e => e.imp_right (fun k => k.imp_right Or.inr)))).mp
    (e.symm.trans e')
  rw [wv'.reset d,move_id] at old
  rw [yv.reset dw.switch]
  exact old

end
end Puente.Cohen
