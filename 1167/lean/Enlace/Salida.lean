import Enlace.EntradaZF
import YesMetaZFC.SetTheory.Replacement
import YesMetaZFC.SetTheory.Choice

/-!
The reverse translation. Index 0 is oldest for PartitionConsistency and
newest for YesMetaZFC. The reversal commutes with both embeddings of a
fresh variable. Identity in the former language is realized via the
extensional equality atom of the latter.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open OAI.PartitionConsistency.SetLanguage OAI.PartitionConsistency.Formula
noncomputable section

abbrev Old := OAI.PartitionConsistency.Formula
variable {n : ℕ} {N : Structure.{0}}

def translate : {n : ℕ} → Old n → Formula 1 n
  | _,.bot => .falsum
  | _,.mem x y => .mem (.bound x.rev) (.bound y.rev)
  | _,.equal x y => Formula.extensionalEq (.bound x.rev) (.bound y.rev)
  | _,.conj p q => .conj (translate p) (translate q)
  | _,.disj p q => .disj (translate p) (translate q)
  | _,.imp p q => .imp (translate p) (translate q)
  | _,.all p => .forallE (translate p)
  | _,.ex p => .existsE (translate p)

theorem closed (p : Old n) : (translate p).FreeClosed := by
  induction p with
  | bot => exact True.intro
  | mem => exact ⟨rfl,rfl⟩
  | equal x y =>
    change (Formula.pairArguments (.bound x.rev) (.bound y.rev)).FreeClosed
    intro i
    fin_cases i <;> rfl
  | conj p q i j | disj p q i j | imp p q i j => exact ⟨i,j⟩
  | all p i | ex p i => exact i

def rho (N : Structure.{0}) (v : Fin n → N.Domain) : Env N n :=
  ⟨v ∘ Fin.rev, fun _ => Classical.choice N.nonempty⟩

theorem rho_push (v : Fin n → N.Domain) (x : N.Domain) :
    (rho N v).push x = rho N (Fin.snoc v x : Fin (n+1) → N.Domain) := by
  rw [Env.mk.injEq]
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change x = (Fin.snoc v x : Fin (n+1) → N.Domain) (Fin.rev 0)
    rw [Fin.rev_zero,Fin.snoc_last]
  · change v j.rev = (Fin.snoc v x : Fin (n+1) → N.Domain) j.succ.rev
    rw [Fin.rev_succ,Fin.snoc_castSucc]

theorem rho_read (v : Fin n → N.Domain) (x : Fin n) :
    Definitional.Term.eval (rho N v) (.bound x.rev) = v x := by
  change v x.rev.rev = _
  rw [Fin.rev_rev]

theorem translate_iff (e : Extensional N) (p : Old n) (v : Fin n → N.Domain) :
    Formula.satisfies (rho N v) (translate p) ↔ Realize N.mem v p := by
  induction p with
  | bot => exact Iff.rfl
  | mem x y => rw [translate,Formula.satisfies_mem_iff,rho_read,rho_read,Realize]
  | equal x y => rw [translate,Formula.satisfies_extensionalEq_iff_eq e,rho_read,rho_read,Realize]
  | conj p q i j => rw [translate,Formula.satisfies_conj_iff,i,j,Realize]
  | disj p q i j => rw [translate,Formula.satisfies_disj_iff,i,j,Realize]
  | imp p q i j => rw [translate,Formula.satisfies_imp_iff,i,j,Realize]
  | all p i => simp only [translate,Formula.satisfies_forall_iff,rho_push,i,Realize]
  | ex p i => simp only [translate,Formula.satisfies_exists_iff,rho_push,i,Realize]

def unary (p : Old (n+1)) : UnarySchema n :=
  ⟨Definitional.ClosedFormula.of_open (translate p) (closed p)⟩

def binary (p : Old (n+2)) : BinarySchema n :=
  ⟨Definitional.ClosedFormula.of_open (translate p) (closed p)⟩

theorem unary_iff (e : Extensional N) (p : Old (n+1)) (v : Fin n → N.Domain) (x : N.Domain) :
    (unary p).denote (rho N v) x ↔ Realize N.mem (Fin.snoc v x) p := by
  rw [unary,UnarySchema.read_open,rho_push,translate_iff e]

theorem binary_iff (e : Extensional N) (p : Old (n+2)) (v : Fin n → N.Domain) (x y : N.Domain) :
    (binary p).denote (rho N v) x y ↔
      Realize N.mem (Fin.snoc (Fin.snoc v x : Fin (n+1) → N.Domain) y) p := by
  rw [binary,BinarySchema.read_open,rho_push,rho_push,translate_iff e]

theorem separation_out (h : N.Models ZF) (p : Old (n+1)) :
    Realize N.mem Fin.elim0 (separation p) := by
  refine (realize_separation _ p).mpr fun v A => ?_
  obtain ⟨B,hB⟩ := ZF.separation_exists_d h (unary p) (rho N v) A
  exact ⟨B,fun x => (hB x).trans (and_congr_right fun _ => unary_iff h.1 p v x)⟩

theorem replacement_out (h : N.Models ZF) (p : Old (n+2)) :
    Realize N.mem Fin.elim0 (replacement p) := by
  refine (realize_replacement _ p).mpr fun v A hA => ?_
  have hi := ZF.exists_functionalImageOn h (binary p) (rho N v) A
  simp only [binary_iff h.1] at hi
  refine hi (fun x hx => (hA x hx).imp fun _ hy => hy.1) ?_
  intro x hx y z hy hz
  obtain ⟨w,_,hw⟩ := hA x hx
  exact (hw y hy).trans (hw z hz).symm

end
end Puente.Enlace
