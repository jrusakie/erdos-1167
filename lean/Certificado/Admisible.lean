import Certificado.Tallos

/-! Magidor conditions with an explicit endpoint. The underlying pair
of graphs does not depend on the endpoint. -/
namespace Puente.Mag
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M}

abbrev Raw (k : Ic M) := Sub k × Sub k

def Refines (p q : Raw k) := (∀ x, q.1 x → p.1 x) ∧ ∀ x, p.2 x → q.2 x
scoped infix:50 " ≼ " => Puente.Mag.Refines

@[fun_prop] theorem df_refines {p q : A → Raw k} (d : Df M p) (e : Df M q) :
    Df M (fun x => p x ≼ q x) := by unfold Refines; fun_prop

theorem Refines.refl (p : Raw k) : p ≼ p := ⟨fun _ h => h,fun _ h => h⟩
theorem Refines.trans {p q r : Raw k} (h : p ≼ q) (g : q ≼ r) : p ≼ r :=
  ⟨fun x l => h.1 _ (g.1 x l),fun x l => g.2 _ (h.2 x l)⟩

namespace Sequence
variable (c : Sequence k χ) {e x y : Point k} {p q : Raw k}

def Next (e : Point k) (s : Sub k) (x b : Point k) :=
  (b = e ∨ s b) ∧ x < b ∧ ∀ y, s y → x < y → b ≤ y

@[mk_iff] structure Adm (e : Point k) (p : Raw k) : Prop where
  fin : Fnt M p.1
  sub : ∀ x, p.1 x → p.2 x
  lt : ∀ x, p.2 x → x < e
  big : c.Big e p.2
  at_stem : ∀ b, p.1 b → c.Big b p.2
  rank : ∀ x, p.2 x → ¬p.1 x → ∃ b, Next e p.1 x b ∧ c.Active b (c.o x)

@[fun_prop] theorem df_adm {a : A → Point k} {f : A → Raw k} (d : Df M a) (g : Df M f) :
    Df M (fun z => c.Adm (a z) (f z)) := by simp_rw [adm_iff]; unfold Next; fun_prop

instance admFact {e : Point k} : Fact (Df M (c.Adm e)) := ⟨by fun_prop⟩

abbrev Cond (e : Point k) := {p : Raw k // c.Adm e p}

instance (e : Point k) : Preorder (c.Cond e) where
  le p q := p.val ≼ q.val
  le_refl _ := Refines.refl _
  le_trans _ _ _ l g := Refines.trans l g

@[fun_prop] theorem df_le {p q : A → c.Cond e} (d : Df M p) (g : Df M q) :
    Df M (fun z => p z ≤ q z) := df_refines (p := fun z => (p z).val) (q := fun z => (q z).val) (by fun_prop) (by fun_prop)

variable {c}

theorem Adm.below (h : c.Adm e p) (g : p.1 x) : x < e := h.lt _ (h.sub _ g)

theorem Adm.top (h : c.Adm e p) (l : p.2 x) (g : ∀ y, p.1 y → y < x) :
    c.Active e (c.o x) := by
  obtain ⟨b,⟨rfl|m,u,_⟩,a⟩ := h.rank x l fun g' => (g _ g').false
  · exact a
  exact (u.asymm (g b m)).elim

theorem Adm.between (h : c.Adm e p) (g : p.1 y) (l : p.2 x) (r : x < y)
    (v : ∀ b, p.1 b → x < b → b < y → c.o b < c.o y) : c.o x < c.o y ∨ p.1 x := by
  by_cases hx : p.1 x
  · exact Or.inr hx
  obtain ⟨b,⟨s,u,w⟩,a⟩ := h.rank x l hx
  have t := w _ g r
  have ne := t.trans_lt (h.below g)
  have f := a.at_lt (ne.trans_le (Mag.below _))
  rcases t.eq_or_lt with rfl|b'
  · exact Or.inl f
  exact Or.inl (f.trans (v b (s.resolve_left ne.ne) u b'))

theorem Adm.below_stem (h : c.Adm e p) (g : p.1 y) (l : p.2 x) (r : x < y)
    (v : ∀ b, p.1 b → x ≤ b → b < y → c.o b < c.o y) : c.o x < c.o y :=
  (h.between g l r fun b m t => v b m t.le).elim id (fun m => v _ m le_rfl r)

def zero (k : Ic M) : Sub k := ⟨fun _ => False,by fun_prop⟩
def all (k : Ic M) : Sub k := ⟨fun _ => True,by fun_prop⟩

theorem free (c : Sequence k χ) : c.Adm (cap k)
    (zero k,⟨fun x => x < cap k,by fun_prop⟩) := by
  have : Nonempty (Point k) := ⟨cap k⟩
  exact ⟨Fnt.empty,fun _ b => b.elim,fun _ h => h,c.lt_big _,
    fun _ h => h.elim,fun _ l _ => ⟨_,⟨Or.inl rfl,l,fun _ h => h.elim⟩,c.active_cap _⟩⟩

end Sequence
end
end Puente.Mag
