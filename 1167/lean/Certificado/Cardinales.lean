import Certificado.Ordenes

/-!
Internal cardinals as initial ordinals. Comparisons are actual injections
in the structure, even when two externally countable sets have different
internal cardinalities.
-/
namespace Puente
noncomputable section
variable {M : Type} [SetModel M] {α β γ : Type} [Cod M α] [Cod M β] [Cod M γ]

@[fun_prop] theorem Df.isMap {f a b : γ → M} (df : Df M f) (da : Df M a) (db : Df M b) :
    Df M (fun x => IsMap (f x) (a x) (b x)) := by
  have e : ∀ F A B : M, IsMap F A B ↔
      (∀ p, p ε F → ∃ x y, x ε A ∧ p = Puente.pr x y) ∧
      (∀ x, x ε A → ∃ y, Puente.pr x y ε F ∧ ∀ z, Puente.pr x z ε F → z = y) ∧
      (∀ x y, x ε A → Puente.pr x y ε F → y ε B) :=
    fun _ _ _ => ⟨fun h => ⟨h.dom,h.tot,h.ran⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [e]
  fun_prop

@[fun_prop] theorem Df.inj {a b : γ → M} (da : Df M a) (db : Df M b) :
    Df M (fun x => Inj (a x) (b x)) := by
  unfold Inj
  fun_prop

@[fun_prop] theorem Df.elEmb {a b : γ → M} (da : Df M a) (db : Df M b) :
    Df M (fun x => Emb M (El (a x)) (El (b x))) :=
  (da.inj db).congrP fun _ => inj_iff.symm

def Initial (o : Od M) := ∀ b : Od M, b < o → ¬ Inj o.val b.val

@[fun_prop] theorem Df.initial {f : γ → Od M} (df : Df M f) :
    Df M (fun x => Initial (f x)) := by unfold Initial; fun_prop

instance initialFact : Fact (Df M (Initial (M := M))) := ⟨by fun_prop⟩

abbrev Ic (M : Type) [SetModel M] := {o : Od M // Initial o}

namespace Ic
def set (k : Ic M) : M := k.val.val
theorem on (k : Ic M) : On k.set := k.val.property
theorem lt_def {j k : Ic M} : j < k ↔ j.set ε k.set := Iff.rfl
theorem mono {j k : Ic M} (h : j ≤ k) : Emb M (El j.set) (El k.set) :=
  Od.mono (a := j.val) (b := k.val) h

theorem maximal {k : Ic M} {x : M} (hx : x ε k.set) : ¬ Emb M (El k.set) (El x) :=
  fun h => k.property ⟨x,k.on.mem hx⟩ hx (inj_iff.mpr h)

theorem le_iff {j k : Ic M} : j ≤ k ↔ Emb M (El j.set) (El k.set) :=
  ⟨mono,fun h => le_of_not_gt fun l => maximal (lt_def.mp l) h⟩

theorem lt_iff {j k : Ic M} : j < k ↔ ¬ Emb M (El k.set) (El j.set) :=
  (not_le (a := k) (b := j)).symm.trans (not_congr le_iff)

theorem exists_least (X : M) : ∃ o : Od M, Inj X o.val ∧ ∀ b : Od M, b < o → ¬ Inj X b.val := by
  obtain ⟨o,h⟩ := Emb.ordinal (M := M) (α := El X)
  exact Od.least (p := fun b => Inj X b.val) (by fun_prop) ⟨o,inj_iff.mpr h⟩

def card (X : M) : Ic M :=
  ⟨(exists_least X).choose,fun b hb h => (exists_least X).choose_spec.2 b hb
    (inj_iff.mpr ((inj_iff.mp (exists_least X).choose_spec.1).trans (inj_iff.mp h)))⟩

theorem to_card (X : M) : Emb M (El X) (El (card X).set) :=
  inj_iff.mp (exists_least X).choose_spec.1

theorem least {X : M} {o : Od M} (h : Emb M (El X) (El o.val)) : (card X).val ≤ o :=
  le_of_not_gt fun b => (exists_least X).choose_spec.2 o b (inj_iff.mpr h)

theorem from_card (X : M) : Emb M (El (card X).set) (El X) := by
  by_cases ne : Nonempty (El X)
  · rcases cmp (Od.order (card X).val) ne.some with h|⟨a,g,dg,hg,l⟩
    · exact h
    · have h : Emb M (El X) (El a.val) :=
        ⟨fun b => ⟨(g b).val,l b⟩,by fun_prop,fun _ _ e =>
          hg (Subtype.ext (congrArg (@Subtype.val M (fun x => x ε a.val)) e))⟩
      exact (not_lt_of_ge (least (o := ⟨a.val,(card X).on.mem a.2⟩) h) a.2).elim
  · apply Emb.of_empty
    intro a
    exact not_lt_of_ge (least (X := X) (o := ⟨a.val,(card X).on.mem a.2⟩)
      (Emb.of_empty fun x => ne ⟨x⟩)) a.2

theorem card_le {X Y : M} : card X ≤ card Y ↔ Emb M (El X) (El Y) := by
  rw [le_iff]
  exact ⟨fun h => (to_card X).trans (h.trans (from_card Y)),
    fun h => (from_card X).trans (h.trans (to_card Y))⟩

@[simp] theorem card_set (k : Ic M) : card k.set = k :=
  le_antisymm (le_iff.mpr (from_card k.set)) (le_iff.mpr (to_card k.set))

theorem card_type (X : M) (k : Ic M) :
    Inj X k.set ∧ Inj k.set X ↔ k = card X := by
  constructor
  · intro h
    exact le_antisymm (le_iff.mpr ((inj_iff.mp h.2).trans (to_card X)))
      (le_iff.mpr ((from_card X).trans (inj_iff.mp h.1)))
  · rintro rfl
    exact ⟨inj_iff.mpr (to_card X),inj_iff.mpr (from_card X)⟩

end Ic

@[fun_prop] theorem Df.icSet {f : γ → Ic M} (df : Df M f) :
    Df M (fun x => (f x).set) := by unfold Ic.set; fun_prop

@[fun_prop] theorem Df.icCard {f : γ → M} (df : Df M f) :
    Df M (fun x => Ic.card (f x)) :=
  Df.of_unique (p := fun x k => Inj (f x) k.set ∧ Inj k.set (f x)) (by fun_prop)
    (fun _ _ => Ic.card_type _ _)

@[fun_prop] theorem Df.icLt {f g : γ → Ic M} (df : Df M f) (dg : Df M g) :
    Df M (fun x => f x < g x) := df.icSet.mem dg.icSet

@[fun_prop] theorem Df.icLe {f g : γ → Ic M} (df : Df M f) (dg : Df M g) :
    Df M (fun x => f x ≤ g x) := by simp only [← not_lt]; fun_prop

end
end Puente
