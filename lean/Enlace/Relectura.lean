import Enlace.SalidaZF

/-!
Translate universal YesMeta sentences back into the original calculus.
The method works for every sentence. Free variables are *excluded by
proof*, rather than silently giving them a default interpretation.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional
open YesMetaZFC.SetTheory.Definitional.Audit
open OAI.PartitionConsistency.Formula
noncomputable section

variable {N : Structure.{0}} {n : ℕ}

def ix (t : Pure.Term n) (h : t.freeSupport = []) : Fin n :=
  match t with
  | .bound i => i.rev
  | .free _ => by contradiction

theorem parts {s t : List FreeVarId} (h : s ++ t = []) : s = [] ∧ t = [] :=
  List.append_eq_nil_iff.mp h

def read : {n : ℕ} → (p : Pure.Formula n) → p.FreeClosed → Old n
  | _,.falsum,_ => .bot
  | _,.truth,_ => .imp .bot .bot
  | _,.mem x y,h => .mem (ix x (parts h).1) (ix y (parts h).2)
  | _,.neg p,h => (read p h).neg
  | _,.conj p q,h => .conj (read p (parts h).1) (read q (parts h).2)
  | _,.disj p q,h => .disj (read p (parts h).1) (read q (parts h).2)
  | _,.imp p q,h => .imp (read p (parts h).1) (read q (parts h).2)
  | _,.iff p q,h => (read p (parts h).1).iff (read q (parts h).2)
  | _,.forallE p,h => .all (read p h)
  | _,.existsE p,h => .ex (read p h)

theorem ix_read (t : Pure.Term n) (ht : t.freeSupport = []) (r : Env N n) :
    (r.bound ∘ Fin.rev) (ix t ht) = Pure.Term.eval r t := by
  cases t with
  | free i => contradiction
  | bound i =>
    change r.bound i.rev.rev = r.bound i
    rw [Fin.rev_rev]

theorem push_read (r : Env N n) (x : N.Domain) :
    (r.push x).bound ∘ Fin.rev =
      (Fin.snoc (r.bound ∘ Fin.rev) x : Fin (n+1) → N.Domain) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Function.comp_apply,Fin.rev_last,Fin.snoc_last]; rfl
  · rw [Function.comp_apply,Fin.rev_castSucc,Fin.snoc_castSucc]; rfl

theorem read_iff (p : Pure.Formula n) (hp : p.FreeClosed) (r : Env N n) :
    Realize N.mem (r.bound ∘ Fin.rev) (read p hp) ↔ Pure.Formula.satisfies r p := by
  induction p with
  | falsum => exact Iff.rfl
  | truth => simp only [read,Realize,Pure.Formula.satisfies,imp_self]
  | mem l k => rw [read,Realize,ix_read,ix_read,Pure.Formula.satisfies]
  | neg p ih => exact not_congr (ih hp r)
  | conj p q i j => exact and_congr (i (parts hp).1 r) (j (parts hp).2 r)
  | disj p q i j => exact or_congr (i (parts hp).1 r) (j (parts hp).2 r)
  | imp p q i j => exact imp_congr (i (parts hp).1 r) (j (parts hp).2 r)
  | iff p q i j =>
    simp only [read,OAI.PartitionConsistency.Formula.iff,Realize,i,j,Pure.Formula.satisfies,iff_def]
  | forallE p i =>
    rw [read,Realize,Pure.Formula.satisfies]
    exact forall_congr' fun x => by rw [← push_read]; exact i hp _
  | existsE p i =>
    rw [read,Realize,Pure.Formula.satisfies]
    exact exists_congr fun x => by rw [← push_read]; exact i hp _

def internalize (p : Project.Sentence) : OAI.PartitionConsistency.Sentence :=
  let q := Audit.Sentence.expand (Project.kernel.{0}).definitions p
  read q.formula q.freeClosed

theorem internalize_iff (he : Extensional N) (p : Project.Sentence) :
    Realize N.mem Fin.elim0 (internalize p) ↔ N.SatisfiesSentence p := by
  let q := Audit.Sentence.expand (Project.kernel.{0}).definitions p
  have H (f : FreeVarId → N.Domain) :
      Realize N.mem Fin.elim0 (internalize p) ↔
      Pure.Formula.satisfies (⟨Fin.elim0,f⟩ : Env N 0) q.formula := by
    have e := read_iff q.formula q.freeClosed (⟨Fin.elim0,f⟩ : Env N 0)
    rw [Subsingleton.elim ((⟨Fin.elim0,f⟩ : Env N 0).bound ∘ Fin.rev)
      (Fin.elim0 : Fin 0 → N.Domain)] at e
    exact e
  refine Iff.trans ?_ (Audit.Structure.satisfiesSentence_expand Project.kernel N he p).symm
  exact ⟨fun h f => (H f).mp h,fun h => (H (fun _ => Classical.choice N.nonempty)).mpr (h _)⟩

end
end Puente.Enlace
