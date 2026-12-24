import Puente.Funciones
import YesMetaZFC.SetTheory.Definitional.Audit
import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.SetTheory.Separation
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.SetTheory.Ord.Natural

/-!
Interface between two membership languages, with no transfer of
well-foundedness. Type M and its membership relation do not change.
In this direction, eliminate the definitional atoms of YesMetaZFC
by its own semantic conservativity theorem, then prove definability
in the Puente sense by induction on *arbitrary* pure formulas.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Audit
open YesMetaZFC.SetTheory.Definitional.Project
noncomputable section

abbrev S (M : Type) [SetModel M] : Structure := ⟨M,⟨emp⟩,SetModel.E⟩

variable {M A : Type} [SetModel M] [Cod M A] {n : ℕ}

theorem extS : Extensional (S M) := ⟨fun _ _ h => set_ext h⟩

structure Good (r : A → Env (S M) n) : Prop where
  bound : ∀ i, Df M (fun a => (r a).bound i)
  free : ∀ i, Df M (fun a => (r a).free i)

theorem Good.const (r : Env (S M) n) : Good (fun _ : A => r) :=
  ⟨fun _ => Df.const _,fun _ => Df.const _⟩

theorem Good.push {r : A → Env (S M) n} (h : Good r) {x : A → M} (dx : Df M x) :
    Good (fun a => (r a).push (x a)) := by
  refine ⟨fun i => ?_,h.free⟩
  exact Fin.cases dx (fun j => h.bound j) i

theorem Good.extend {r : A → Env (S M) n} (h : Good r) :
    Good (fun z : A × M => (r z.1).push z.2) := by
  have t : Good (fun z : A × M => r z.1) :=
    ⟨fun i => (h.bound i).comp Df.fst',fun i => (h.free i).comp Df.fst'⟩
  exact t.push Df.snd'

theorem Good.term {r : A → Env (S M) n} (h : Good r) (t : Pure.Term n) :
    Df M (fun a => Pure.Term.eval (r a) t) := by
  cases t with
  | free i => exact h.free i
  | bound i => exact h.bound i

theorem pure_df (φ : Pure.Formula n) {A : Type} [Cod M A]
    {r : A → Env (S M) n} (h : Good r) :
    Df M (fun a => Pure.Formula.satisfies (r a) φ) := by
  induction φ generalizing A with
  | falsum => exact Df.const False
  | truth => exact Df.const True
  | mem l k => exact (h.term l).mem (h.term k)
  | neg _ ih => exact (ih h).not
  | conj _ _ ih ik => exact (ih h).and (ik h)
  | disj _ _ ih ik => exact (ih h).or (ik h)
  | imp _ _ ih ik => exact (ih h).imp (ik h)
  | iff _ _ ih ik => exact (ih h).iff (ik h)
  | forallE φ ih =>
    exact Df.all (p := fun a (x : M) => Pure.Formula.satisfies ((r a).push x) φ) (ih h.extend)
  | existsE φ ih =>
    exact Df.ex (p := fun a (x : M) => Pure.Formula.satisfies ((r a).push x) φ) (ih h.extend)

theorem project_df (φ : Formula 1 n) {r : A → Env (S M) n} (h : Good r) :
    Df M (fun a => Formula.satisfies (r a) φ) :=
  (pure_df (Definitional.Audit.Formula.expand kernel.definitions φ) h).congrP
    (fun a => Definitional.Audit.Semantics.satisfies_expand kernel extS (r a) φ)

theorem unary_df (r : Env (S M) n) (φ : UnarySchema n) :
    Df M (fun a : M => φ.denote r a) :=
  (project_df φ.code.erase ((Good.const (A := M) r).push Df.id)).congrP (φ.denote_iff r)

theorem binary_df (r : Env (S M) n) (φ : BinarySchema n) :
    Df M (fun z : M × M => φ.denote r z.1 z.2) :=
  (project_df φ.code.erase (((Good.const (A := M × M) r).push Df.fst').push Df.snd')).congrP
    (fun _ => φ.denote_iff _ _ _)

end
end Puente.Enlace
