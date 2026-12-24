import Certificado.Sucesor

/-!
Cardinalities of internal subsets and initial segments. The function
'num' is used only with definable predicates in the comparison lemmas.
-/
namespace Puente
noncomputable section
variable {M : Type} [SetModel M] {α β γ : Type} [Cod M α] [Cod M β] [Cod M γ]

def num (M : Type) [SetModel M] {α : Type} [Cod M α] [Small M α] (p : α → Prop) : Ic M :=
  Ic.card (compr p)

@[fun_prop] theorem Df.num [Small M α] {p : γ → α → Prop} (d : Df M (fun z : γ × α => p z.1 z.2)) :
    Df M (fun c => Puente.num M (p c)) := (Df.compr d).icCard

section
variable [Small M α] {p q : α → Prop}
theorem num_sub [h : Fact (Df M p)] : num M p = Ic.mk M {x // p x} := by
  unfold num Ic.mk
  congr 1
  apply set_ext
  intro x
  rw [mem_compr h.out]
  constructor
  · rintro ⟨a,rfl,ha⟩
    exact mem_all (M := M) (⟨a,ha⟩ : {x // p x})
  · intro hx
    obtain ⟨a,he⟩ := of_mem_all hx
    exact ⟨a.val,he,a.property⟩

theorem num_mono (dp : Df M p) (dq : Df M q) (h : ∀ a, p a → q a) :
    num M p ≤ num M q := by
  refine Ic.card_le.mpr (Emb.of_subset fun x hx => ?_)
  obtain ⟨a,rfl,ha⟩ := (mem_compr dp).mp hx
  exact (cd_mem_compr dq).mpr (h _ ha)

theorem num_le (dp : Df M p) : num M p ≤ Ic.mk M α := by
  have : Fact (Df M p) := ⟨dp⟩
  rw [num_sub]
  exact Ic.mk_le.mpr Emb.sub

theorem num_eq (h : ∀ a, p a ↔ q a) : num M p = num M q :=
  congrArg _ (funext fun a => propext (h a))

theorem num_all : num M (fun _ : α => True) = Ic.mk M α := by
  have : Fact (Df M (fun _ : α => True)) := ⟨by fun_prop⟩
  exact le_antisymm (num_le (by fun_prop)) (by
    rw [num_sub,Ic.mk_le]
    exact ⟨fun a => ⟨a,trivial⟩,by fun_prop,fun _ _ h => congrArg Subtype.val h⟩)

theorem num_empty (h : ∀ a, ¬ p a) (k : Ic M) : num M p ≤ k := by
  have eq : p = fun _ => False := funext fun a => propext (iff_false_intro (h a))
  subst p
  have : Fact (Df M (fun _ : α => False)) := ⟨by fun_prop⟩
  rw [num_sub,← Ic.card_set k,← Ic.mk_el,Ic.mk_le]
  exact Emb.of_empty fun x => x.property

theorem num_inj [Small M β] {q' : β → Prop} (dp : Df M p) (dq : Df M q') {f : α → β}
    (df : Df M f) (m : ∀ x, p x → q' (f x))
    (i : ∀ x, p x → ∀ y, p y → f x = f y → x = y) : num M p ≤ num M q' := by
  have : Fact (Df M p) := ⟨dp⟩
  have : Fact (Df M q') := ⟨dq⟩
  rw [num_sub,num_sub,Ic.mk_le]
  exact ⟨fun x => ⟨f x.1,m x.1 x.2⟩,by fun_prop,fun x y e =>
    Subtype.ext (i _ x.2 _ y.2 (congrArg Subtype.val e))⟩

theorem num_range [Small M β] {q' : β → Prop} (dp : Df M p) (dq : Df M q') {f : α → β}
    (df : Df M f) (s : ∀ b, q' b → ∃ a, p a ∧ f a = b) : num M q' ≤ num M p := by
  have : Fact (Df M p) := ⟨dp⟩
  have : Fact (Df M q') := ⟨dq⟩
  rw [num_sub,num_sub,Ic.mk_le]
  obtain ⟨g,dg,hg⟩ := choice (M := M) (R := fun (y : {b // q' b}) (x : {a // p a}) => f x.val = y.val)
    (by fun_prop) fun y => by
      obtain ⟨a,ha,e⟩ := s _ y.property
      exact ⟨⟨a,ha⟩,e⟩
  exact ⟨g,dg,fun x y e => Subtype.ext (by rw [← hg x,← hg y,e])⟩

end

namespace Ic

abbrev V (k : Ic M) := {a : Od M // a < k.val}

theorem mk_V (k : Ic M) : mk M k.V = k := by
  unfold mk
  have h : all M k.V = k.set := by
    refine set_ext fun x => ⟨fun hx => ?_,fun hx => ?_⟩
    · obtain ⟨a,rfl⟩ := of_mem_all hx
      exact a.2
    · exact mem_all (M := M) (⟨⟨x,k.on.mem hx⟩,hx⟩ : k.V)
  rw [h,card_set]

theorem V_lt {k : Ic M} (x : k.V) : num M (fun y : k.V => y < x) < k := by
  have e : compr (M := M) (fun y : k.V => y < x) = x.val.val := by
    refine set_ext fun z => ?_
    rw [mem_compr (by fun_prop : Df M (fun y : k.V => y < x))]
    constructor
    · rintro ⟨y,rfl,hy⟩
      exact hy
    · intro hz
      exact ⟨⟨⟨z,x.val.property.mem hz⟩,k.on.1 _ x.2 _ hz⟩,rfl,hz⟩
  rw [num,e]
  exact (mem_iff x.val.property k).mp x.2

theorem V_proj {k : Ic M} (x : k.V) {a : M} (h : a ε x.val.val) :
    ∃ y : k.V, y.val.val = a ∧ y < x :=
  ⟨⟨⟨a,x.val.property.mem h⟩,k.on.1 _ x.2 _ h⟩,rfl,h⟩

theorem V_infinite (k : Ic M) (h : omega M ≤ k) : Emb M (Om M) k.V :=
  infinite.mp ((mk_V k).symm ▸ h)

theorem V_pos (k : Ic M) (h : omega M ≤ k) : Nonempty k.V := by
  obtain ⟨f,_⟩ := k.V_infinite h
  exact ⟨f Om.zero⟩

theorem omega_pos {k : Ic M} (h : omega M ≤ k) {p : α → Prop} [Small M α] (hp : ∀ x, ¬p x) :
    num M p < k := by
  have eq : p = fun _ => False := funext fun a => propext (iff_false_intro (hp a))
  subst p
  have : Fact (Df M (fun _ : α => False)) := ⟨by fun_prop⟩
  rw [num_sub,← mk_V k,mk_lt]
  rintro ⟨g,_⟩
  exact (g (k.V_pos h).some).property

end Ic
end
end Puente
