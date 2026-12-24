import Certificado.OrdenSubido
import Certificado.RadoGeneral

/-! Small compatible unions in the internal Cohen forcing. -/
namespace Puente.Cohen
noncomputable section
variable {M A X J : Type} [SetModel M] [Cod M A] [Cod M X] [Small M X] {k : Ic M}
  [Cod M J] [Small M J] {p q : Cohen k X}

def Compatible (p q : Cohen k X) : Prop := ∀ x b d, assigns p x b → assigns q x d → b = d

@[fun_prop] theorem df_compatible {p q : A → Cohen k X} (d : Df M p) (e : Df M q) :
    Df M (fun a => Compatible (p a) (q a)) := by unfold Compatible; fun_prop

theorem Compatible.symm (h : Compatible p q) : Compatible q p := fun _ _ _ a b => (h _ _ _ b a).symm
theorem compatible (p : Cohen k X) : Compatible p p := p.property.2

theorem common {r : Cohen k X} (l : r ≤ p) (m : r ≤ q) : Compatible p q :=
  fun _ _ _ a b => r.property.2 _ _ _ (l _ a) (m _ b)

theorem Compatible.extend (h : Compatible p q) (hi : Ic.omega M < k) :
    ∃ r : Cohen k X, r ≤ p ∧ r ≤ q := by
  let S : Fn M (X × Prop) Prop := ⟨fun z => p.val z ∨ q.val z,by fun_prop⟩
  have v : IsAssignment k S := by
    refine ⟨num_union hi p.val.df q.val.df p.property.1 q.property.1,?_⟩
    rintro x b d (m|m) (l|l)
    · exact p.property.2 _ _ _ m l
    · exact h _ _ _ m l
    · exact h.symm _ _ _ m l
    exact q.property.2 _ _ _ m l
  exact ⟨⟨S,v⟩,fun _ l => Or.inl l,fun _ l => Or.inr l⟩

theorem fragment {s : J → Prop} (d : Df M s) (l : num M s < k)
    {f : J → X} {g : J → Prop} (df : Df M f) (dg : Df M g)
    (v : ∀ i, s i → ∀ j, s j → f i = f j → g i = g j) :
    ∃ p : Cohen k X, ∀ x b, assigns p x b ↔ ∃ j, s j ∧ x = f j ∧ b = g j := by
  let P : Fn M (X × Prop) Prop := ⟨fun z => ∃ j, s j ∧ z.1 = f j ∧ z.2 = g j,by fun_prop⟩
  have m : IsAssignment k P := by
    refine ⟨(num_range d P.df (f := fun j => (f j,g j)) (by fun_prop) ?_).trans_lt l,?_⟩
    · rintro ⟨x,b⟩ ⟨j,h,rfl,rfl⟩; exact ⟨j,h,rfl⟩
    · rintro x b c ⟨i,h,rfl,rfl⟩ ⟨j,t,e,rfl⟩; exact v _ h _ t e
  exact ⟨⟨P,m⟩,fun _ _ => Iff.rfl⟩

theorem union (a : k.Inacc) {s : J → Prop} (d : Df M s) (l : num M s < k)
    {f : J → Cohen k X} (df : Df M f) (v : ∀ i, s i → ∀ j, s j → Compatible (f i) (f j)) :
    ∃ p : Cohen k X, ∀ x b, assigns p x b ↔ ∃ j, s j ∧ assigns (f j) x b := by
  let P : Fn M (X × Prop) Prop := ⟨fun z => ∃ j, s j ∧ (f j).val z,by fun_prop⟩
  have m : IsAssignment k P := by
    refine ⟨num_cover_lt a.uncountable d P.df (R := fun j z => (f j).val z)
      (by fun_prop) (l.trans_eq a.eq.symm) (fun j _ => (f j).property.1) (fun _ h => h),?_⟩
    rintro x b c ⟨i,h,m⟩ ⟨j,t,r⟩
    exact v _ h _ t _ _ _ m r
  exact ⟨⟨P,m⟩,fun _ _ => Iff.rfl⟩

theorem lower (a : k.Inacc) {s : J → Prop} (d : Df M s) (l : num M s < k)
    {f : J → Cohen k X} (df : Df M f) (v : ∀ i, s i → ∀ j, s j → Compatible (f i) (f j))
    (h : ∀ i, s i → f i ≤ p) :
    ∃ q, q ≤ p ∧ ∀ i, s i → q ≤ f i := by
  obtain ⟨u,t⟩ := union a d l df v
  have y : Compatible u p := by
    intro x b c m n
    obtain ⟨i,w,e⟩ := (t x b).mp m
    exact (f i).property.2 _ _ _ e (h _ w _ n)
  obtain ⟨q,g,z⟩ := y.extend a.uncountable
  exact ⟨q,z,fun i w => g.trans (le_iff.mpr fun x b m => (t _ _).mpr ⟨i,w,m⟩)⟩

end
end Puente.Cohen
