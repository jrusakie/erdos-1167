import Certificado.Paso

/-! Internal sizes under deletion, restriction and isomorphic copies. -/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A B Z : Type} [SetModel M] [Cod M A] [Cod M B] [Cod M Z]

omit [Cod M A] in
@[fun_prop] theorem Df.set_mk {p : Z → A → Prop} {x : Z → A}
    (d : Df M (fun z => p z (x z))) :
    Df M (fun z => x z ∈ {y | p z y}) := d

theorem choose_part [Small M A] [b : Nonempty B] {p : A → Prop} {R : A → B → Prop}
    (dp : Df M p) (dr : Df M (fun z : A × B => R z.1 z.2)) (h : ∀ a, p a → ∃ b, R a b) :
    ∃ f : A → B, Df M f ∧ ∀ a, p a → R a (f a) := by
  refine choice (M := M) (R := fun a b => p a → R a b) (by fun_prop) fun a => ?_
  by_cases ha : p a
  · obtain ⟨y,e⟩ := h a ha
    exact ⟨y,fun _ => e⟩
  · exact ⟨b.some,fun h => (ha h).elim⟩

variable [Small M A] {X Y : Set A} {k : Ic M}

theorem count_sub [h : Fact (Df M (fun x => x ∈ X))] :
    countIn M X = Ic.mk M {x // x ∈ X} := num_sub

theorem count_le (dx : Df M (fun x => x ∈ X)) : countIn M X ≤ Ic.mk M A := num_le dx

theorem num_one_more {p q : A → Prop} (dp : Df M p) (dq : Df M q) (a : A)
    (h : ∀ x, p x → x = a ∨ q x) : num M p ≤ (num M q).plus := by
  classical
  unfold num
  rw [Ic.plus_card,Ic.card_le]
  let g (x : El (compr (M := M) p)) := if x.val = cd a then compr (M := M) q else x.val
  have mem : ∀ x : El (compr (M := M) p), x.val ≠ cd a → x.val ε compr q := by
    intro x e
    obtain ⟨y,hy,ey⟩ := (mem_compr dp).mp x.2
    exact (mem_compr dq).mpr ⟨y,hy,(h _ ey).resolve_left fun he => e (hy.trans (congrArg cd he))⟩
  have valid : ∀ x, g x ε suc (compr q) := fun x => by
    unfold g
    split
    · exact mem_suc.mpr (.inr rfl)
    · exact mem_suc.mpr (.inl (mem _ ‹_›))
  refine ⟨fun x => ⟨g x,valid x⟩,by unfold g; fun_prop,fun x y hxy => Subtype.ext ?_⟩
  have e : g x = g y := congrArg Subtype.val hxy
  unfold g at e
  split_ifs at e with ex ey ey
  · exact ex.trans ey.symm
  · have hy := mem y ey
    rw [← e] at hy
    exact (mem_irrefl _ hy).elim
  · have hx := mem x ex
    rw [e] at hx
    exact (mem_irrefl _ hx).elim
  · exact e

theorem count_insert (dx : Df M (fun x => x ∈ X)) (a : A) :
    countIn M (insert a X) ≤ (countIn M X).plus :=
  num_one_more (by simp only [Set.mem_insert_iff]; fun_prop) dx a fun _ h => h

theorem Ic.plus_lt_infinite [StableOmega M] (hi : Ic.omega M ≤ k) {l : Ic M} (hl : l < k) :
    l.plus < k := (Ic.plus_lt hl).trans_eq (Ic.plus_infinite hi)

theorem count_delete [StableOmega M] (dx : Df M (fun x => x ∈ X)) (dy : Df M (fun x => x ∈ Y))
    (hi : Ic.omega M ≤ countIn M X) (h : Y ⊆ X) (a : A) (ha : ∀ x ∈ X, x = a ∨ x ∈ Y) :
    countIn M Y = countIn M X :=
  le_antisymm (count_mono dy dx h) (le_of_not_gt fun l =>
    not_lt_of_ge (num_one_more dx dy a ha) (Ic.plus_lt_infinite hi l))

theorem count_inj [Small M B] {T : Set B} (dx : Df M (fun x => x ∈ X)) (dt : Df M (fun x => x ∈ T))
    {f : A → B} (df : Df M f) (h : MapsTo f X T) (i : InjOn f X) :
    countIn M X ≤ countIn M T :=
  num_inj dx dt df (fun _ hx => h hx) (fun _ hx _ hy => i hx hy)

theorem count_exact (dx : Df M (fun x => x ∈ X)) (h : k ≤ countIn M X) :
    ∃ f : k.V → A, Df M f ∧ Function.Injective f ∧ ∀ x, f x ∈ X := by
  have : Fact (Df M (fun x => x ∈ X)) := ⟨dx⟩
  rw [count_sub,← Ic.mk_V k] at h
  obtain ⟨f,df,i⟩ := Ic.mk_le.mp h
  exact ⟨fun x => (f x).1,by fun_prop,fun _ _ e => i (Subtype.ext e),fun x => (f x).2⟩

omit [Small M A] in
theorem df_range {f : A → B} (df : Df M f) : Df M (fun y => y ∈ range f) := by
  simp only [mem_range]
  fun_prop

theorem count_range [Small M B] {f : A → B} (df : Df M f) (hi : Function.Injective f) :
    countIn M (range f) = Ic.mk M A := by
  rw [← image_univ,count_image (by simp; fun_prop) df hi.injOn,enum_in]

theorem count_some (_dx : Df M (fun x => x ∈ X)) (hi : Ic.omega M ≤ countIn M X) :
    X.Nonempty := by
  by_contra h
  exact not_lt_of_ge hi (Ic.omega_pos le_rfl fun x hx => h ⟨x,hx⟩)

end
end Puente
