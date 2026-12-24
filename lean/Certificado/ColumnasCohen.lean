import Certificado.Movimientos

/-! Equality of columns is rigid on a fixed cut. -/
namespace Puente.Cohen
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Cod M W] [Small M W]
  [LinearOrder W] {k : Ic M} {D E : Axes k X W} {Z R S : W → Prop}
  {x y z w v : W} {t u : Triple W} {i j : k.V}

omit [LinearOrder W] in
theorem extend_add (s : ∀ a, Z a → R a) (l : R x) : ∀ a, add Z x a → R a := by
  rintro a (rfl|b)
  · exact l
  exact s _ b

theorem Pattern.shift (p : Pattern R D) (s : ∀ a, Z a → R a)
    (l : R x) (m : R y) (g : Slot Z x y) (a : Within (add Z x) t) (b : Within (add Z x) u) :
    D t i = D u j ↔ D (move x y t) i = D (move x y u) j :=
  p (g.motion s l m) a b _ _

theorem Pattern.move_one (p : Pattern R D) (s : ∀ a, Z a → R a)
    (l : R x) (m : R y) (g : Slot Z x y) (a : Within Z t) (b : Within (add Z x) u) :
    D t i = D u j ↔ D t i = D (move x y u) j := by
  rw [p.shift s l m g (a.mono (fun _ z => .inr z)) b,g.unchanged a]

theorem Pattern.constant_aux (p : Pattern R D) (s : ∀ a, Z a → R a)
    (l : R x) (m : R y) (n : R z) (g : Slot (add Z y) x z)
    (a : Within (add Z z) t) (e : D (move z y t) i = D (move z x t) i) :
    D (move z y t) i = D t i := by
  have b := p.move_one (extend_add s m) l n g (a.moved y)
    ((a.moved x).mono (fun _ u => u.imp_right Or.inr)) |>.mp e
  have d : Slot Z x z := fun _ h => g _ (.inr h)
  rwa [d.reset a,move_id] at b

theorem Pattern.constant (p : Pattern R D) (s : ∀ a, Z a → R a)
    (l : R x) (m : R y) (n : R z) (v : Slot Z x z) (w : Slot Z y z)
    (a : Within (add Z z) t) (e : D (move z y t) i = D (move z x t) i)
    (ne : y ≠ x) : D (move z y t) i = D t i := by
  rcases lt_trichotomy y z with h|rfl|h
  · rcases lt_or_gt_of_ne ne with g|g
    · exact p.constant_aux s l m n (v.insert (.inl ⟨g,h⟩)) a e
    exact e.trans (p.constant_aux s m l n (w.insert (.inl ⟨g,g.trans h⟩)) a e.symm)
  · rw [move_id]
  rcases lt_or_gt_of_ne ne with g|g
  · exact e.trans (p.constant_aux s m l n (w.insert (.inr ⟨g,h.trans g⟩)) a e.symm)
  exact p.constant_aux s l m n (v.insert (.inr ⟨g,h⟩)) a e

def Extends (E D : Axes k X W) := ∃ r : Fn M k.V k.V, ∀ t i, E t (r i) = D t i

omit [LinearOrder W] in
theorem Extends.refl (D : Axes k X W) : Extends D D :=
  ⟨⟨id,Df.id⟩,fun _ _ => rfl⟩

omit [LinearOrder W] in
theorem Extends.trans {F : Axes k X W} (a : Extends E D) (b : Extends D F) : Extends E F := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,w⟩ := b
  exact ⟨⟨fun i => r (s i),by fun_prop⟩,fun t i => (h t (s i)).trans (w t i)⟩

theorem Extends.move_one (h : Extends E D) (p : Pattern R E) (s : ∀ a, Z a → R a)
    (l : R x) (m : R y) (g : Slot Z x y) (a : Within Z t) (b : Within (add Z x) u) :
    E t i = D u j ↔ E t i = D (move x y u) j := by
  obtain ⟨r,h⟩ := h
  rw [← h u j,← h (move x y u) j]
  exact p.move_one s l m g a b

theorem Extends.shift (h : Extends E D) (p : Pattern R E) (s : ∀ a, Z a → R a)
    (l : R x) (m : R y) (g : Slot Z x y) (a : Within (add Z x) t) (b : Within (add Z x) u) :
    E t i = D u j ↔ E (move x y t) i = D (move x y u) j := by
  obtain ⟨r,h⟩ := h
  rw [← h u j,← h (move x y u) j]
  exact p.shift s l m g a b

end
end Puente.Cohen
