import Certificado.Interna
import Certificado.Objetos
import Certificado.Aritmetica

/-!
External presentation of internal measures. A filter may be applied to an
arbitrary predicate by upward closure. Dichotomy, completeness and
normality are required only for families coded in the structure. In
particular, countability of the structure does not contradict completeness.
-/
namespace Puente
open Filter
noncomputable section

variable {M A B C : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Cod M C]

structure Ultra (k : Ic M) (D : Filter A) : Prop where
  ne : D.NeBot
  df : Df M (fun p : Fn M A Prop => ∀ᶠ a in D, p a)
  split : ∀ p : A → Prop, Df M p → (∀ᶠ a in D, p a) ∨ ∀ᶠ a in D, ¬p a
  meet : ∀ {I : Type} [Cod M I] [Small M I], Ic.mk M I < k →
    ∀ p : I → A → Prop, Df M (fun z : I × A => p z.1 z.2) →
    (∀ i, ∀ᶠ a in D, p i a) → ∀ᶠ a in D, ∀ i, p i a

structure Normal (k : Ic M) (D : Filter A) (s : A → B → Prop) [Small M B]
    : Prop extends Ultra k D where
  ds : Df M (fun z : A × B => s z.1 z.2)
  small : ∀ᶠ a in D, num M (s a) < k
  fine : ∀ b, ∀ᶠ a in D, s a b
  diag : ∀ p : B → A → Prop, Df M (fun z : B × A => p z.1 z.2) →
    (∀ b, ∀ᶠ a in D, p b a) → ∀ᶠ a in D, ∀ b, s a b → p b a

variable {D : Filter A} {k : Ic M}

namespace Ultra

@[fun_prop] theorem eventually (u : Ultra k D) {p : B → A → Prop}
    (dp : Df M (fun z : B × A => p z.1 z.2)) :
    Df M (fun b => ∀ᶠ a in D, p b a) :=
  u.df.comp (Df.lam dp fun b => dp.sec b)

theorem neg (u : Ultra k D) {p : A → Prop} (d : Df M p) :
    (∀ᶠ a in D, ¬p a) ↔ ¬∀ᶠ a in D, p a := by
  let := u.ne
  exact ⟨fun n h => (h.and n).exists.elim fun _ e => e.2 e.1, (u.split p d).resolve_left⟩

theorem shrink (u : Ultra k D) [Small M B] {q : B → Prop}
    (dq : Df M q) (h : num M q < k)
    (p : B → A → Prop) (dp : Df M (fun z : B × A => p z.1 z.2))
    (l : ∀ b, q b → ∀ᶠ a in D, p b a) : ∀ᶠ a in D, ∀ b, q b → p b a := by
  have : Fact (Df M q) := ⟨dq⟩
  rw [num_sub] at h
  have hh := u.meet h (fun b a => p b.val a)
    (dp.comp (f := fun z : {b // q b} × A => (z.1.val,z.2)) (by fun_prop)) (fun b => l _ b.property)
  exact hh.mono fun _ e b hb => e ⟨b,hb⟩

theorem some (u : Ultra k D) [Small M B] {q : B → Prop}
    (dq : Df M q) (h : num M q < k)
    {p : B → A → Prop} (dp : Df M (fun z : B × A => p z.1 z.2))
    (l : ∀ᶠ a in D, ∃ b, q b ∧ p b a) : ∃ b, q b ∧ ∀ᶠ a in D, p b a := by
  let := u.ne
  by_contra e
  have hh := u.shrink dq h (fun b a => ¬p b a) dp.not
    fun b hb => (u.neg (dp.sec b)).mpr fun x => e ⟨b,hb,x⟩
  obtain ⟨_,⟨b,hb,r⟩,s⟩ := (l.and hh).exists
  exact s b hb r

theorem const (u : Ultra k D) [Small M B] (h : Ic.mk M B < k)
    {f : A → B} (df : Df M f) : ∃ b, ∀ᶠ a in D, f a = b := by
  obtain ⟨b,_,h⟩ := u.some (q := fun _ : B => True) (by fun_prop) (by rwa [num_all])
    (p := fun b a => f a = b) (by fun_prop) (Eventually.of_forall fun a => ⟨f a,trivial,rfl⟩)
  exact ⟨b,h⟩

end Ultra

namespace Normal
variable [Small M B] {s : A → B → Prop}

theorem press (u : Normal k D s) {p : B → A → Prop}
    (dp : Df M (fun z : B × A => p z.1 z.2))
    (l : ∀ᶠ a in D, ∃ b, s a b ∧ p b a) : ∃ b, ∀ᶠ a in D, p b a := by
  let := u.ne
  by_contra e
  have hh := u.diag (fun b a => ¬p b a) dp.not fun b => (u.neg (dp.sec b)).mpr fun x => e ⟨b,x⟩
  obtain ⟨_,⟨b,hb,r⟩,t⟩ := (l.and hh).exists
  exact t b hb r

theorem trace (u : Normal k D s) {p : B → A → Prop}
    (dp : Df M (fun z : B × A => p z.1 z.2)) :
    ∀ᶠ a in D, ∀ b, s a b → (p b a ↔ ∀ᶠ x in D, p b x) := by
  apply u.diag
  · exact dp.iff ((u.eventually dp).comp Df.fst')
  intro b
  by_cases e : ∀ᶠ a in D, p b a
  · exact e.mono fun _ h => iff_of_true h e
  · exact ((u.neg (dp.sec b)).mpr e).mono fun _ h => iff_of_false h e

end Normal
end
end Puente
