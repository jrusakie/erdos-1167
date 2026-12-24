import Certificado.Solovay

/-!
Coded Boolean ultrafilters. Only predicates in the model are queried.
A predicate is represented by its graph, uniformly in parameters.
-/
namespace Puente
open Filter
noncomputable section

variable {M A B Z : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Cod M Z]

abbrev Mass (M A : Type) [SetModel M] [Cod M A] [Small M A] := Fn M (Fn M A Prop) Prop

def Likes (U : Mass M A) (p : A → Prop) : Prop :=
  ∃ X : Fn M A Prop, U X ∧ ∀ x, X x ↔ p x

@[fun_prop] theorem Df.likes {W : Z → Mass M A} (d : Df M W) {p : Z → A → Prop}
    (dp : Df M (fun z : Z × A => p z.1 z.2)) :
    Df M (fun z => Likes (W z) (p z)) := by unfold Likes; fun_prop

theorem likes_iff (U : Mass M A) (X : Fn M A Prop) : Likes U X ↔ U X := by
  refine ⟨?_,fun h => ⟨X,h,fun _ => Iff.rfl⟩⟩
  rintro ⟨Y,h,e⟩
  exact (show Y = X from Fn.ext (funext fun x => propext (e x))) ▸ h

theorem Likes.df {U : Mass M A} {p : A → Prop} (h : Likes U p) : Df M p := by
  obtain ⟨X,_,e⟩ := h
  exact (show X.toFun = p from funext (fun x => propext (e x))) ▸ X.df

structure Valid (U : Mass M A) : Prop where
  full : Likes U (fun _ => True)
  neg : ∀ X : Fn M A Prop, Likes U (fun x => ¬ X x) ↔ ¬U X
  and : ∀ X Y : Fn M A Prop, U X → U Y → Likes U (fun x => X x ∧ Y x)

@[fun_prop] theorem Df.valid {W : Z → Mass M A} (d : Df M W) :
    Df M (fun z => Valid (W z)) := by
  have eq (U : Mass M A) : Valid U ↔ Likes U (fun _ => True) ∧
      (∀ X : Fn M A Prop, Likes U (fun x => ¬ X x) ↔ ¬U X) ∧
      ∀ X Y : Fn M A Prop, U X → U Y → Likes U (fun x => X x ∧ Y x) :=
    ⟨fun h => ⟨h.full,h.neg,h.and⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp_rw [eq]
  fun_prop

namespace Valid
variable {U : Mass M A} {p q : A → Prop}

theorem compl (h : Valid U) (d : Df M p) :
    Likes U (fun x => ¬p x) ↔ ¬Likes U p :=
  (h.neg ⟨p,d⟩).trans (not_congr (likes_iff U ⟨p,d⟩).symm)

theorem inter (h : Valid U) (l : Likes U p) (r : Likes U q) :
    Likes U (fun x => p x ∧ q x) :=
  h.and _ _ ((likes_iff _ ⟨p,l.df⟩).mp l) ((likes_iff _ ⟨q,r.df⟩).mp r)

theorem some (h : Valid U) (l : Likes U p) : ∃ x, p x := by
  by_contra! e
  have eq : p = fun _ => ¬True := funext fun x => propext (iff_of_false (e x) (by simp))
  rw [eq] at l
  exact ((h.compl (by fun_prop : Df M (fun _ : A => True))).mp l) h.full

theorem mono (h : Valid U) (l : Likes U p) (d : Df M q) (e : ∀ x, p x → q x) :
    Likes U q := by
  by_contra n
  obtain ⟨x,a,b⟩ := h.some (h.inter l ((h.compl d).mpr n))
  exact b (e x a)

theorem agree (h : Valid U) (dp : Df M p) (dq : Df M q) {r : A → Prop}
    (hr : Likes U r) (e : ∀ x, r x → (p x ↔ q x)) : Likes U p ↔ Likes U q :=
  ⟨fun l => h.mono (h.inter hr l) dq fun x a => (e x a.1).mp a.2,
    fun l => h.mono (h.inter hr l) dp fun x a => (e x a.1).mpr a.2⟩

def toFilter (U : Mass M A) (h : Valid U) : Filter A where
  sets := {s | ∃ p, Likes U p ∧ ∀ x, p x → x ∈ s}
  univ_sets := ⟨_,h.full,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro a b ⟨p,hp,e⟩ sub
    exact ⟨p,hp,fun x l => sub (e x l)⟩
  inter_sets := by
    rintro a b ⟨p,hp,e⟩ ⟨q,hq,g⟩
    exact ⟨_,h.inter hp hq,fun x l => ⟨e x l.1,g x l.2⟩⟩

theorem eventually (h : Valid U) (d : Df M p) :
    (∀ᶠ x in toFilter U h, p x) ↔ Likes U p := by
  refine ⟨?_,fun l => ⟨p,l,fun _ hp => hp⟩⟩
  rintro ⟨q,hq,e⟩
  exact h.mono hq d e

end Valid
end
end Puente
