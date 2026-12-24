import Certificado.Critico

/-!
Bounded comprehensions, images, and small unions in an arbitrary model.
All variable domains in this file are objects of the structure.
-/
namespace Puente
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Cod M B] {x y z : M} {k : Ic M}

theorem mem_raw {p : M → Prop} (d : Df M p) (b : M) (h : ∀ a, p a → a ε b) :
    z ε compr p ↔ p z := by
  rw [mem_compr' (compr_ex d b h)]
  simp [cd_self]

theorem Df.raw {p : A → M → Prop} (d : Df M (fun z : A × M => p z.1 z.2))
    (b : A → M) (h : ∀ i a, p i a → a ε b i) : Df M (fun i => (Puente.compr (p i) : M)) :=
  Df.compr' d fun i => compr_ex (d.sec i) (b i) (h i)

def pick (x : M) (p : M → Prop) : M := compr (fun a => a ε x ∧ p a)

theorem mem_pick {p : M → Prop} (d : Df M p) : z ε pick x p ↔ z ε x ∧ p z :=
  mem_raw (by fun_prop) x fun _ h => h.1

@[fun_prop] theorem Df.pick {x : A → M} {p : A → M → Prop} (dx : Df M x)
    (d : Df M (fun z : A × M => p z.1 z.2)) :
    Df M (fun a => Puente.pick (x a) (p a)) :=
  Df.raw (p := fun i b => b ε x i ∧ p i b) (by fun_prop) x fun _ _ h => h.1

def send (x : M) (f : M → M) : M := compr (fun b => ∃ a, a ε x ∧ b = f a)

theorem mem_send {f : M → M} (d : Df M f) : z ε send x f ↔ ∃ a, a ε x ∧ z = f a := by
  refine mem_raw (by fun_prop) (img (fun a : El x => f a.val)) ?_
  rintro _ ⟨a,ha,rfl⟩
  exact (mem_img (d.comp (f := fun a : El x => a.val) (by fun_prop))).mpr ⟨⟨a,ha⟩,rfl⟩

@[fun_prop] theorem Df.send {x : A → M} {f : A → M → M} (dx : Df M x)
    (d : Df M (fun z : A × M => f z.1 z.2)) : Df M (fun a => Puente.send (x a) (f a)) := by
  refine Df.raw (p := fun i b => ∃ a, a ε x i ∧ b = f i a)
    (by fun_prop) (fun i => Puente.img (fun a : El (x i) => f i a.val)) ?_
  rintro i _ ⟨a,ha,rfl⟩
  exact (mem_img ((d.sec i).comp (f := fun a : El (x i) => a.val)
    (by fun_prop))).mpr ⟨⟨a,ha⟩,rfl⟩

theorem incl.antisymm (h : incl x y) (g : incl y x) : x = y := set_ext fun _ => ⟨h _,g _⟩
theorem incl.left (x y : M) : incl x (un x y) := fun _ h => mem_un.mpr (.inl h)
theorem incl.right (x y : M) : incl y (un x y) := fun _ h => mem_un.mpr (.inr h)
theorem incl.join (h : incl x z) (g : incl y z) : incl (un x y) z :=
  fun a e => (mem_un.mp e).elim (h a) (g a)
theorem incl.empty (x : M) : incl emp x := fun a e => (not_mem_emp a e).elim
theorem incl.card (h : incl x y) : Ic.card x ≤ Ic.card y := Ic.card_le.mpr (Emb.of_subset h)

namespace Ic
theorem covered [Small M A] {p : A → Prop} {f : A → M}
    (hi : omega M ≤ k) (dp : Df M p) (df : Df M f) (s : num M p ≤ k)
    (l : ∀ a, p a → card (f a) ≤ k) (e : ∀ b, b ε x → ∃ a, p a ∧ b ε f a) : card x ≤ k := by
  rw [← mk_el,← num_all]
  refine num_cover hi dp (by fun_prop) (R := fun a (b : El x) => b.val ε f a)
    (by fun_prop) s (fun a ha => ?_) (fun b _ => e _ b.property)
  refine le_trans (card_le.mpr (Emb.of_subset ?_)) (l a ha)
  intro z hz
  obtain ⟨b,rfl,hb⟩ := (mem_compr (by fun_prop : Df M (fun b : El x => b.val ε f a))).mp hz
  exact hb

theorem covered_lt [Small M A] {p : A → Prop} {f : A → M}
    (hi : k.Inacc) (dp : Df M p) (df : Df M f) (s : num M p < k)
    (l : ∀ a, p a → card (f a) < k) (e : ∀ b, b ε x → ∃ a, p a ∧ b ε f a) : card x < k := by
  rw [← mk_el,← num_all]
  refine num_cover_lt hi.uncountable dp (by fun_prop) (R := fun a (b : El x) => b.val ε f a)
    (by fun_prop) (s.trans_eq hi.eq.symm) (fun a ha => ?_) (fun b _ => e _ b.property)
  refine lt_of_le_of_lt (card_le.mpr (Emb.of_subset ?_)) (l a ha)
  intro z hz
  obtain ⟨b,rfl,hb⟩ := (mem_compr (by fun_prop : Df M (fun b : El x => b.val ε f a))).mp hz
  exact hb

theorem card_un (hi : omega M ≤ k) (hx : card x ≤ k) (hy : card y ≤ k) : card (un x y) ≤ k := by
  have ht := num_all (M := M) (α := Prop) |>.trans_le
    ((Ic.mk_le.mpr (Sq.of_inf (k.V_infinite hi)).prop_le).trans_eq (Ic.mk_V _))
  classical
  refine covered hi (by fun_prop) (f := fun a : Prop => if a then x else y) (by fun_prop) ht ?_ ?_
  · intro a _
    split <;> assumption
  · intro b hb
    rcases mem_un.mp hb with g|g
    · exact ⟨True,trivial,by simpa using g⟩
    · exact ⟨False,trivial,by simpa using g⟩

theorem Inacc.un_lt (hi : k.Inacc) (hx : card x < k) (hy : card y < k) : card (un x y) < k :=
  (card_un (le_max_left (omega M) (max (card x) (card y)))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
    (max_lt hi.uncountable (max_lt hx hy))

theorem Inacc.pow_lt (hi : k.Inacc) (hx : card x < k) : card (pow x) < k := by
  rw [← exp_eq]
  exact hi.limit _ hx

theorem Inacc.space (hi : k.Inacc) (hx : card x < k) (hy : card y < k) :
    card (pairSpace x y) < k := hi.pow_lt (hi.pow_lt (hi.un_lt hx hy))

theorem card_send {f : M → M} (df : Df M f) : card (send x f) ≤ card x := by
  apply card_le.mpr
  refine Emb.of_surj (g := fun a : El x =>
    (⟨f a.val,(mem_send df).mpr ⟨_,a.property,rfl⟩⟩ : El (send x f))) (by fun_prop) ?_
  intro b
  obtain ⟨a,ha,e⟩ := (mem_send df).mp b.property
  exact ⟨⟨a,ha⟩,Subtype.ext e.symm⟩

theorem card_emp (hi : omega M ≤ k) : card (emp : M) < k := by
  rw [card_lt]
  rintro ⟨f,_⟩
  let a := (k.V_pos hi).some
  let z := f ⟨a.val.val,a.property⟩
  exact not_mem_emp _ z.property

end Ic
end
end Puente
