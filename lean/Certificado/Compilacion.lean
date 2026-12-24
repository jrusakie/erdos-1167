import Certificado.Registros

/-!
Ordinary set-theoretic forcing for the nine constructors. The compiler
does not depend on the generic, the condition, or the input variables.
It keeps one old tuple in position zero and the n function slots after
that tuple. A bounded old quantifier and a function quantifier perform
different variable shifts.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient
open OAI.PartitionConsistency.Formula
namespace Puente.Fragment.Form
open Tables Code
noncomputable section

variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {A : Obj M} {n : ℕ} {Γ : Fin n → Arrow M}

variable (P) in
def compile : {A : Obj M} → {n : ℕ} → {Γ : Fin n → Arrow M} →
    Form M A Γ → Code M (n+1)
  | _,_,_,.chk t dt => mem 0 (.inr (test P t dt))
  | _,_,_,.app i x s _ _ => bind Formula.ex emp (merge Formula.conj
      (rel (entries P x s) 1 0) (mem 0 (.inl i.succ.succ)))
  | _,_,_,.and φ ψ => merge Formula.conj (compile φ) (compile ψ)
  | _,_,_,.or φ ψ => merge Formula.disj (compile φ) (compile ψ)
  | _,_,_,.imp φ ψ => merge Formula.imp (compile φ) (compile ψ)
  | A,_,_,.all X φ => bind Formula.all emp (merge Formula.imp
      (rel (slices M P A.ty X.ty) 1 0) ((compile φ).pre dropOld))
  | A,_,_,.ex X φ => bind Formula.ex emp (merge Formula.conj
      (rel (slices M P A.ty X.ty) 1 0) ((compile φ).pre dropOld))
  | _,_,_,.allF B φ => bind Formula.all emp (merge Formula.imp
      (maps 0 (domain M P B.src.ty) (domain M P B.tgt.ty)) ((compile φ).pre Code.swap))
  | _,_,_,.exF B φ => bind Formula.ex emp (merge Formula.conj
      (maps 0 (domain M P B.src.ty) (domain M P B.tgt.ty)) ((compile φ).pre Code.swap))

variable {G : GenericFilter P} [hG : Fact (Gen M G)]

theorem eval_compile (φ : Form M A Γ) : ∀ (a : A.ty) (v : Fin n → Ext M G),
    eval SetModel.E (vl G) (Fin.cons (vl G (ck M P a)) v) (compile P φ) ↔ holds G φ a v := by
  induction φ with
  | chk t dt =>
    intro a v
    rw [compile,eval_mem]
    exact test_iff t dt a
  | app i x s dx ds =>
    intro a v
    simp only [compile,eval_ex,eval_and,eval_rel,eval_mem]
    change (∃ z, pr (vl G (ck M P a)) z ε vl G (entries P x s) ∧ z ε v i) ↔ _
    simp only [entries_iff dx ds,exists_eq_left,holds]
  | and φ ψ ih ik => intro a v; rw [compile,eval_and,ih,ik,holds]
  | or φ ψ ih ik => intro a v; rw [compile,eval_or,ih,ik,holds]
  | imp φ ψ ih ik => intro a v; rw [compile,eval_imp,ih,ik,holds]
  | all X φ ih =>
    intro a v
    simp only [compile,eval_all,eval_imp,eval_rel,eval_pre,dropOld_eq,holds]
    constructor
    · exact fun h x => (ih (a,x) v).mp (h _ ((slices_iff X.ty a _).mpr ⟨x,rfl⟩))
    · intro h z hz
      obtain ⟨x,rfl⟩ := (slices_iff X.ty a z).mp hz
      exact (ih (a,x) v).mpr (h x)
  | ex X φ ih =>
    intro a v
    simp only [compile,eval_ex,eval_and,eval_rel,eval_pre,dropOld_eq,holds]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨x,rfl⟩ := (slices_iff X.ty a z).mp hz
      exact ⟨x,(ih (a,x) v).mp h⟩
    · rintro ⟨x,h⟩
      exact ⟨_,(slices_iff X.ty a _).mpr ⟨x,rfl⟩,(ih (a,x) v).mpr h⟩
  | allF B φ ih =>
    intro a v
    simp only [compile,eval_all,eval_imp,eval_maps,eval_pre,swap_eq,holds]
    constructor
    · exact fun h f => (ih a _).mp (h _ (map_of_new f))
    · intro h z hz
      obtain ⟨f,rfl⟩ := new_of_map (X := B.src.ty) (S := B.tgt.ty) (z := z) hz
      exact (ih a _).mpr (h f)
  | exF B φ ih =>
    intro a v
    simp only [compile,eval_ex,eval_and,eval_maps,eval_pre,swap_eq,holds]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨f,rfl⟩ := new_of_map (X := B.src.ty) (S := B.tgt.ty) (z := z) hz
      exact ⟨f,(ih a _).mp h⟩
    · rintro ⟨f,h⟩
      exact ⟨_,map_of_new f,(ih a _).mpr h⟩

end
end Puente.Fragment.Form
