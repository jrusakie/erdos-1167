import Certificado.VentanaCohen

/-! Replacing a single point in the same cut. -/
namespace Puente.Cohen
noncomputable section
variable {W : Type} [LinearOrder W] {Z R S : W → Prop} {x y z w v : W} {t : Triple W}

def add (Z : W → Prop) (x : W) (u : W) := u = x ∨ Z u

def changeAt (x y u : W) := if u = x then y else u

def move (x y : W) (t : Triple W) := changeAt x y ∘ t

def Slot (Z : W → Prop) (x y : W) :=
  ∀ z, Z z → z < x ∧ z < y ∨ x < z ∧ y < z

theorem Slot.symm (h : Slot Z x y) : Slot Z y x :=
  fun _ b => (h _ b).imp And.symm And.symm

theorem Slot.trans (h : Slot Z x y) (g : Slot Z y z) : Slot Z x z := by
  intro a b
  rcases h a b with l|l <;> rcases g a b with r|r
  · exact .inl ⟨l.1,r.2⟩
  · exact (l.2.not_ge r.1.le).elim
  · exact (l.2.not_ge r.1.le).elim
  exact .inr ⟨l.1,r.2⟩

theorem Slot.fresh (h : Slot Z x y) : ¬ Z x :=
  fun p => (h _ p).elim (fun l => lt_irrefl _ l.1) (fun l => lt_irrefl _ l.1)

theorem Slot.insert (h : Slot Z x y) (l : z < x ∧ z < y ∨ x < z ∧ y < z) :
    Slot (add Z z) x y := by
  rintro a (rfl|p)
  · exact l
  exact h _ p

theorem Gap.slot (g : Gap R y Z w) (a : ¬Z y) : Slot Z y w := by
  intro x b
  rcases lt_or_gt_of_ne (show x ≠ y from fun e => a (e ▸ b)) with l|l
  · exact .inl ⟨l,g.2.2 _ b l⟩
  exact .inr ⟨l,g.2.1.trans l⟩

theorem upper_slot (a : ¬ Z y) (l : y < z) (u : ∀ x, Z x → y < x → z < x) :
    Slot Z y z := by
  intro x p
  rcases lt_or_gt_of_ne (show x ≠ y from fun e => a (e ▸ p)) with b|b
  · exact .inl ⟨b,b.trans l⟩
  exact .inr ⟨b,u _ p b⟩

theorem Slot.fixed (h : Slot Z x y) {u : W} (l : Z u) : changeAt x y u = u :=
  ite_eq_right (show u ≠ x from fun e => h.fresh (e ▸ l))

@[simp] theorem here (x y : W) : changeAt x y x = y := ite_eq_left rfl

theorem Slot.motion (h : Slot Z x y) (s : ∀ u, Z u → R u) (l : R x) (m : R y) :
    Motion R (add Z x) (changeAt x y) := by
  refine ⟨fun _ a => a.elim (fun e => e.symm ▸ l) (s _),?_,?_⟩
  · rintro a (rfl|t)
    · rw [here]; exact m
    rw [h.fixed t]; exact s _ t
  intro a ha b hb
  change add Z x a at ha
  change add Z x b at hb
  rcases ha with rfl|u
  · rcases hb with rfl|v
    · exact fun g => (lt_irrefl _ g).elim
    intro g
    rw [here,h.fixed v]
    exact ((h b v).resolve_left (fun e => e.1.not_ge g.le)).2
  rcases hb with e|v
  · subst b
    intro g
    rw [h.fixed u,here]
    exact ((h _ u).resolve_right (fun e => e.1.not_ge g.le)).2
  rw [h.fixed u,h.fixed v]
  exact id

omit [LinearOrder W] in
theorem Within.mono (h : Within Z t) (l : ∀ x, Z x → S x) : Within S t :=
  fun i => l _ (h i)

theorem Within.moved (h : Within (add Z x) t) (y : W) : Within (add Z y) (move x y t) := by
  intro i
  change add Z y (changeAt x y (t i))
  by_cases a : t i = x
  · exact .inl (by rw [a,here])
  rw [show changeAt x y (t i) = t i from ite_eq_right a]
  exact .inr ((h i).resolve_left a)

omit [LinearOrder W] in
theorem Within.switch (h : Within (add (add Z x) y) t) : Within (add (add Z y) x) t :=
  h.mono (fun _ m => m.elim (fun e => .inr (.inl e))
    (fun p => p.imp_right Or.inr))

theorem Slot.unchanged (g : Slot Z x y) (h : Within Z t) : move x y t = t :=
  funext fun i => g.fixed (h i)

theorem Slot.reset (g : Slot Z y z) (h : Within (add Z x) t) :
    move y z (move x y t) = move x z t := by
  funext i
  change changeAt y z (changeAt x y (t i)) = changeAt x z (t i)
  by_cases e : t i = x
  · rw [e,here,here,here]
  simp only [changeAt,ite_eq_right e]
  exact g.fixed ((h i).resolve_left e)

@[simp] theorem move_id (x : W) (t : Triple W) : move x x t = t := by
  funext i
  exact show changeAt x x (t i) = t i by simp [changeAt]; exact Eq.symm

end
end Puente.Cohen
