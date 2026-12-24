import Certificado.Grafos

/-!
The simple language in a countable model. A context has an old parameter
type A (also used for tuples), and a finite list Γ of function sorts.
Formulas carry proofs that every ground test and term is definable.
This prevents a quantifier over an external power set of a countable model
from entering the truth lemma. Functions are first-class bound variables.
-/
open OAI.PartitionConsistency.ForcingQuotient
namespace Puente.Fragment
open Tables
noncomputable section

structure Obj (M : Type) [SetModel M] where
  ty : Type
  code : Cod M ty
  small : @Small M _ ty code

attribute [instance] Obj.code Obj.small

structure Arrow (M : Type) [SetModel M] where
  src : Obj M
  tgt : Obj M

variable {M : Type} [SetModel M]

def pack (M : Type) [SetModel M] (X : Type) [c : Cod M X] [s : Small M X] : Obj M := ⟨X,c,s⟩

def Obj.prod (A X : Obj M) : Obj M := pack M (A.ty × X.ty)

/-- All nine constructors of the fragment, with scoped variables. -/
inductive Form (M : Type) [SetModel M] : Obj M → {n : ℕ} → (Fin n → Arrow M) → Type 1
  | app {A : Obj M} {n} {Γ : Fin n → Arrow M} (i : Fin n)
      (x : A.ty → (Γ i).src.ty) (s : A.ty → (Γ i).tgt.ty)
      (dx : Df M x) (ds : Df M s) : Form M A Γ
  | chk {A : Obj M} {n} {Γ : Fin n → Arrow M} (t : A.ty → Prop) (dt : Df M t) : Form M A Γ
  | and {A : Obj M} {n} {Γ : Fin n → Arrow M} (a b : Form M A Γ) : Form M A Γ
  | or {A : Obj M} {n} {Γ : Fin n → Arrow M} (a b : Form M A Γ) : Form M A Γ
  | imp {A : Obj M} {n} {Γ : Fin n → Arrow M} (a b : Form M A Γ) : Form M A Γ
  | all {A : Obj M} {n} {Γ : Fin n → Arrow M} (X : Obj M) (body : Form M (A.prod X) Γ) : Form M A Γ
  | ex {A : Obj M} {n} {Γ : Fin n → Arrow M} (X : Obj M) (body : Form M (A.prod X) Γ) : Form M A Γ
  | allF {A : Obj M} {n} {Γ : Fin n → Arrow M} (B : Arrow M) (body : Form M A (Fin.cons B Γ)) :
      Form M A Γ
  | exF {A : Obj M} {n} {Γ : Fin n → Arrow M} (B : Arrow M) (body : Form M A (Fin.cons B Γ)) :
      Form M A Γ

variable {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {A : Obj M} {n : ℕ} {Γ : Fin n → Arrow M}

abbrev Rows (M P : Type) [SetModel M] [Cod M P] [Preorder P] (B : Arrow M) :=
  Table M P B.src.ty B.tgt.ty

abbrev Env (M P : Type) [SetModel M] [Cod M P] [Preorder P] {n} (Γ : Fin n → Arrow M) :=
  (i : Fin n) → Rows M P (Γ i)

def next {B : Arrow M} (c : Rows M P B) (v : Env M P Γ) : Env M P (Fin.cons B Γ) :=
  fun i => Fin.cases (motive := fun j => Rows M P
    ((Fin.cons B Γ : Fin (n+1) → Arrow M) j)) c v i

namespace Form

/-- Raw forcing on ordinary set names. An allF operand is tested at every
stronger condition where the new name is forced to be a function. -/
def raw : {A : Obj M} → {n : ℕ} → {Γ : Fin n → Arrow M} →
    Form M A Γ → A.ty → (Fin n → M) → P → Prop
  | _,_,_,.app i x s _ _,a,v,p => Entry p (v i) (x a) (s a)
  | _,_,_,.chk t _,a,_,_ => t a
  | _,_,_,.and φ ψ,a,v,p => raw φ a v p ∧ raw ψ a v p
  | _,_,_,.or φ ψ,a,v,p => ∀ q ≤ p, ∃ r ≤ q, raw φ a v r ∨ raw ψ a v r
  | _,_,_,.imp φ ψ,a,v,p => ∀ q ≤ p, raw φ a v q → raw ψ a v q
  | _,_,_,.all X φ,a,v,p => ∀ i : X.ty, raw φ (a,i) v p
  | _,_,_,.ex X φ,a,v,p => ∀ q ≤ p, ∃ r ≤ q, ∃ i : X.ty, raw φ (a,i) v r
  | _,_,_,.allF B φ,a,v,p => ∀ q ≤ p, ∀ τ, Typed B.src.ty B.tgt.ty q τ →
      raw φ a (Fin.cons τ v) q
  | _,_,_,.exF B φ,a,v,p => ∀ q ≤ p, ∃ r ≤ q, ∃ τ, Typed B.src.ty B.tgt.ty r τ ∧
      raw φ a (Fin.cons τ v) r

/-- The simple forcing relation. The only tables quantified over are
those coded in M. Val is exactly the original PName.Val. -/
def simple : {A : Obj M} → {n : ℕ} → {Γ : Fin n → Arrow M} →
    Form M A Γ → A.ty → Env M P Γ → P → Prop
  | _,_,_,.app i x s _ _,a,v,p => ((v i).row (x a)).Val p (s a)
  | _,_,_,.chk t _,a,_,_ => t a
  | _,_,_,.and φ ψ,a,v,p => simple φ a v p ∧ simple ψ a v p
  | _,_,_,.or φ ψ,a,v,p => ∀ q ≤ p, ∃ r ≤ q, simple φ a v r ∨ simple ψ a v r
  | _,_,_,.imp φ ψ,a,v,p => ∀ q ≤ p, simple φ a v q → simple ψ a v q
  | _,_,_,.all X φ,a,v,p => ∀ i : X.ty, simple φ (a,i) v p
  | _,_,_,.ex X φ,a,v,p => ∀ q ≤ p, ∃ r ≤ q, ∃ i : X.ty, simple φ (a,i) v r
  | _,_,_,.allF B φ,a,v,p => ∀ c : Rows M P B, simple φ a (next (B := B) c v) p
  | _,_,_,.exF B φ,a,v,p => ∀ q ≤ p, ∃ r ≤ q, ∃ c : Rows M P B, simple φ a (next (B := B) c v) r

/-- Truth inside the extension. The quantifiers for functions range over
all internal function graphs of the extension, with no reference to names. -/
def holds (G : GenericFilter P) [Fact (Gen M G)] : {A : Obj M} → {n : ℕ} →
    {Γ : Fin n → Arrow M} → Form M A Γ → A.ty → (Fin n → Ext M G) → Prop
  | _,_,_,.app i x s _ _,a,v => pr (vl G (ck M P (x a))) (vl G (ck M P (s a))) ε v i
  | _,_,_,.chk t _,a,_ => t a
  | _,_,_,.and φ ψ,a,v => holds G φ a v ∧ holds G ψ a v
  | _,_,_,.or φ ψ,a,v => holds G φ a v ∨ holds G ψ a v
  | _,_,_,.imp φ ψ,a,v => holds G φ a v → holds G ψ a v
  | _,_,_,.all X φ,a,v => ∀ i : X.ty, holds G φ (a,i) v
  | _,_,_,.ex X φ,a,v => ∃ i : X.ty, holds G φ (a,i) v
  | _,_,_,.allF B φ,a,v => ∀ f : New M G B.src.ty B.tgt.ty, holds G φ a (Fin.cons (cd f) v)
  | _,_,_,.exF B φ,a,v => ∃ f : New M G B.src.ty B.tgt.ty, holds G φ a (Fin.cons (cd f) v)

theorem raw_mono (φ : Form M A Γ) : ∀ {a : A.ty} {v : Fin n → M} {p q : P},
    raw φ a v p → q ≤ p → raw φ a v q := by
  induction φ with
  | app i x s _ _ => exact fun h hq => Entry.mono h hq
  | chk => exact fun h _ => h
  | and φ ψ ih ik => exact fun h hq => ⟨ih h.1 hq,ik h.2 hq⟩
  | or | imp | ex | allF | exF => exact fun h hq r hr => h r (hr.trans hq)
  | all X φ ih => exact fun h hq i => ih (h i) hq

theorem raw_dense (φ : Form M A Γ) : ∀ {a : A.ty} {v : Fin n → M} {p : P},
    (∀ q ≤ p, ∃ r ≤ q, raw φ a v r) → raw φ a v p := by
  induction φ with
  | app => exact fun h => MemF.dense h
  | chk =>
    intro a v p h
    obtain ⟨_,_,ht⟩ := h p le_rfl
    exact ht
  | and φ ψ ih ik =>
    intro a v p h
    exact ⟨ih fun q hq => (h q hq).imp fun _ hr => ⟨hr.1,hr.2.1⟩,
      ik fun q hq => (h q hq).imp fun _ hr => ⟨hr.1,hr.2.2⟩⟩
  | or | ex | exF =>
    intro a v p h q hq
    obtain ⟨r,hr,hf⟩ := h q hq
    obtain ⟨s,hs,hh⟩ := hf r le_rfl
    exact ⟨s,hs.trans hr,hh⟩
  | imp φ ψ ih ik =>
    intro a v p h q hq hφ
    refine ik fun r hr => ?_
    obtain ⟨s,hs,hh⟩ := h r (hr.trans hq)
    exact ⟨s,hs,hh s le_rfl (φ.raw_mono hφ (hs.trans hr))⟩
  | all X φ ih =>
    intro a v p h i
    exact ih fun q hq => (h q hq).imp fun _ hr => ⟨hr.1,hr.2 i⟩
  | allF B φ ih =>
    intro a v p h q hq τ hτ
    refine ih fun r hr => ?_
    obtain ⟨s,hs,hh⟩ := h r (hr.trans hq)
    exact ⟨s,hs,hh s le_rfl τ (hτ.mono (hs.trans hr))⟩

end Form
end
end Puente.Fragment
