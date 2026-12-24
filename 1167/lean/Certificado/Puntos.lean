import Certificado.Pesos

/-! Initial segments including the terminal ordinal. The same carrier
is used for all the measures in the recursion. -/
namespace Puente.Mag
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M}

abbrev Point (k : Ic M) := {x : Od M // x ≤ k.val}
def cap (k : Ic M) : Point k := ⟨k.val,le_rfl⟩
def inc (x : k.V) : Point k := ⟨x.val,x.property.le⟩
def width (x : Point k) : Ic M := Ic.card x.val.val
abbrev Sub (k : Ic M) := Fn M (Point k) Prop
abbrev Weight (k : Ic M) := Mass M (Point k)
abbrev Family (k χ : Ic M) := Fn M χ.V (Weight k)

@[fun_prop] theorem df_inc {x : A → k.V} (d : Df M x) :
    Df M (fun a => inc (x a)) := by unfold inc; fun_prop

@[fun_prop] theorem df_width {x : A → Point k} (d : Df M x) :
    Df M (fun a => width (x a)) := by unfold width; fun_prop

theorem inc_lt (x : k.V) : inc x < cap k := x.property
theorem below (x : Point k) : x ≤ cap k := x.property
theorem inc_inj : Function.Injective (inc (k := k)) :=
  fun _ _ e => Subtype.ext (congrArg (fun z : Point k => z.val) e)
theorem as_inc {x : Point k} (l : x < cap k) : ∃ a : k.V, x = inc a :=
  ⟨⟨x.val,l⟩,rfl⟩
@[simp] theorem cap_width (k : Ic M) : width (cap k) = k := Ic.card_set _
theorem width_lt {x : Point k} (l : x < cap k) : width x < k :=
  (Ic.mem_iff x.val.property _).mp l

theorem width_size (x : Point k) : num M (fun y => y < x) = width x := by
  have e : compr (M := M) (fun y => y < x) = x.val.val := by
    refine set_ext fun z => ?_
    rw [mem_compr (by fun_prop : Df M (fun y => y < x))]
    constructor
    · rintro ⟨y,rfl,l⟩; exact l
    · intro l
      let a : Od M := ⟨z,x.val.property.mem l⟩
      have ha : a < x.val := l
      exact ⟨⟨a,(ha.le.trans x.property)⟩,rfl,ha⟩
  exact congrArg Ic.card e

theorem represented {x : Point k} {i : Ic M} (h : i < width x) :
    ∃ b : Point k, b < x ∧ width b = i := by
  have f : i.val < x.val := by
    by_contra! e
    have l := Ic.card_le.mpr (Od.mono e)
    exact h.not_ge (l.trans_eq (Ic.card_set i))
  exact ⟨⟨i.val,f.le.trans x.property⟩,f,Ic.card_set _⟩

@[mk_iff] structure NM (χ : Ic M) (x : Point k) (U : Weight k) : Prop where
  valid : Valid U
  lt : Likes U (fun y => y < x)
  tail : ∀ b, b < x → Likes U (fun y => b < y)
  normal : ∀ B : Fn M (Point k) (Sub k), (∀ b, b < x → U (B b)) →
    Likes U (fun y => ∀ b, b < y → B b y)
  strong : ∀ b, b < x → (width b).exp < width x
  large : χ.exp < width x

@[fun_prop] theorem df_nm {x : A → Point k} {U : A → Weight k} (d : Df M x) (u : Df M U) :
    Df M (fun a => NM χ (x a) (U a)) := by
  simp_rw [nM_iff]
  fun_prop

namespace NM
variable {x : Point k} {U : Weight k}

theorem limit (n : NM χ x U) (v : Ic M) (h : v < width x) : v.exp < width x := by
  obtain ⟨b,l,rfl⟩ := represented h
  exact n.strong _ l

theorem diag (n : NM χ x U) {B : Point k → Point k → Prop}
    (d : Df M (fun z : Point k × Point k => B z.1 z.2))
    (h : ∀ b, b < x → Likes U (B b)) : Likes U (fun y => ∀ b, b < y → B b y) :=
  n.normal ⟨fun b => ⟨B b,d.sec b⟩,Df.lam d (fun b => d.sec b)⟩
    (fun b l => (likes_iff _ _).mp (h b l))

theorem meet (n : NM χ x U) [Small M A] (l : Ic.mk M A < width x)
    {B : A → Point k → Prop} (d : Df M (fun z : A × Point k => B z.1 z.2))
    (h : ∀ a, Likes U (B a)) : Likes U (fun y => ∀ a, B a y) := by
  obtain ⟨b,hb,e⟩ := represented l
  have w := (width_size b).trans e
  have : Fact (Df M (fun y => y < b)) := ⟨by fun_prop⟩
  rw [num_sub] at w
  obtain ⟨f,df,j⟩ := Ic.mk_le.mp w.ge
  have u := n.diag (B := fun c y => ∀ a, (f a).val = c → B a y) (by fun_prop) (by
    intro c _
    by_cases q : ∃ a, (f a).val = c
    · obtain ⟨a,rfl⟩ := q
      exact n.valid.mono (h a) (by fun_prop) fun _ hh _ e => (j (Subtype.ext e)) ▸ hh
    · exact n.valid.mono n.valid.full (by fun_prop) fun _ _ a e => (q ⟨a,e⟩).elim)
  exact n.valid.mono (n.valid.inter u (n.tail _ hb)) (by fun_prop)
    fun _ e a => e.1 _ ((f a).property.trans e.2) a rfl

end NM
end
end Puente.Mag
