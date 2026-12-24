import Certificado.Verdad

/-!
Capture-free compilation to the very same formulas used by Derives.
There are two kinds of slots. A parameter is an ordinary ground name
and a variable gets an arbitrary element of the extension. The syntax
and the parameter list are fixed *before* a generic is supplied.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open OAI.PartitionConsistency.SetLanguage
namespace Puente.Fragment

structure Code (M : Type) (n : ℕ) where
  k : ℕ
  body : Formula k
  slot : Fin k → Fin n ⊕ M

namespace Code
variable {M N : Type} {n m k : ℕ}

def fill (c : M → N) (v : Fin n → N) (t : Fin k → Fin n ⊕ M) : Fin k → N :=
  fun i => Sum.elim v c (t i)

def eval (E : N → N → Prop) (c : M → N) (v : Fin n → N) (d : Code M n) : Prop :=
  Realize E (fill c v d.slot) d.body

def pre (d : Code M n) (r : Fin n → Fin m) : Code M m :=
  ⟨d.k,d.body,fun i => (d.slot i).map r id⟩

theorem eval_pre (E : N → N → Prop) (c : M → N) (v : Fin m → N) (d : Code M n)
    (r : Fin n → Fin m) : eval E c v (d.pre r) ↔ eval E c (v ∘ r) d := by
  unfold eval pre
  dsimp only
  suffices fill c v (fun i => (d.slot i).map r id) = fill c (v ∘ r) d.slot by rw [this]
  funext i
  simp only [fill]
  cases d.slot i <;> rfl

def merge (f : ∀ {l}, Formula l → Formula l → Formula l) (d e : Code M n) : Code M n :=
  ⟨d.k+e.k,f (rename (Fin.castAdd e.k) d.body) (rename (Fin.natAdd d.k) e.body),
    Fin.append d.slot e.slot⟩

theorem left {l : ℕ} (c : M → N) (v : Fin n → N) (s : Fin k → Fin n ⊕ M)
    (t : Fin l → Fin n ⊕ M) : fill c v (Fin.append s t) ∘ Fin.castAdd l = fill c v s := by
  funext i
  simp [fill]

theorem right {l : ℕ} (c : M → N) (v : Fin n → N) (s : Fin k → Fin n ⊕ M)
    (t : Fin l → Fin n ⊕ M) : fill c v (Fin.append s t) ∘ Fin.natAdd k = fill c v t := by
  funext i
  simp [fill]

variable (E : N → N → Prop) (c : M → N) (v : Fin n → N) (d e : Code M n)

theorem eval_and : eval E c v (merge Formula.conj d e) ↔ eval E c v d ∧ eval E c v e := by
  simp only [merge,eval,Realize,realize_rename,left,right]

theorem eval_or : eval E c v (merge Formula.disj d e) ↔ eval E c v d ∨ eval E c v e := by
  simp only [merge,eval,Realize,realize_rename,left,right]

theorem eval_imp : eval E c v (merge Formula.imp d e) ↔ (eval E c v d → eval E c v e) := by
  simp only [merge,eval,Realize,realize_rename,left,right]

/-- Redirect exactly the bound slots to the final variable. The placeholder
in the slot left behind by a bound occurrence is never inspected. -/
def lower (a : M) : Fin (n+1) ⊕ M → Fin n ⊕ M :=
  Sum.elim (Fin.cases (.inr a) Sum.inl) Sum.inr

def redirect (i : Fin k) : Fin (n+1) ⊕ M → Fin (k+1) :=
  Sum.elim (Fin.cases (Fin.last k) (fun _ => i.castSucc)) (fun _ => i.castSucc)

def bind (b : ∀ {l}, Formula (l+1) → Formula l) (a : M) (u : Code M (n+1)) : Code M n :=
  ⟨u.k, b (rename (fun i => redirect i (u.slot i)) u.body), lower a ∘ u.slot⟩

theorem under (a : M) (u : Code M (n+1)) (x : N) :
    (Fin.snoc (fill c v (lower a ∘ u.slot)) x : Fin (u.k+1) → N) ∘
      (fun i => redirect i (u.slot i)) = fill c (Fin.cons x v) u.slot := by
  funext i
  let w := fill c v (lower a ∘ u.slot)
  change (Fin.snoc w x : Fin (u.k+1) → N) (redirect i (u.slot i)) = Sum.elim (Fin.cons x v) c (u.slot i)
  have he : w i = Sum.elim v c (lower a (u.slot i)) := rfl
  generalize u.slot i = z at he ⊢
  cases z with
  | inr y => rw [show redirect i (Sum.inr y : Fin (n+1) ⊕ M) = i.castSucc from rfl,
      Fin.snoc_castSucc,he]; rfl
  | inl j =>
    revert he
    refine Fin.cases ?_ (fun t => ?_) j
    · intro _
      change (Fin.snoc w x : Fin (u.k+1) → N) (Fin.last u.k) = x
      rw [Fin.snoc_last]
    · intro h
      rw [show redirect i (Sum.inl t.succ : Fin (n+1) ⊕ M) = i.castSucc from rfl,
        Fin.snoc_castSucc,h]
      rfl

theorem eval_all (a : M) (u : Code M (n+1)) :
    eval E c v (bind Formula.all a u) ↔ ∀ x, eval E c (Fin.cons x v) u := by
  simp only [bind,eval,Realize,realize_rename,under]

theorem eval_ex (a : M) (u : Code M (n+1)) :
    eval E c v (bind Formula.ex a u) ↔ ∃ x, eval E c (Fin.cons x v) u := by
  simp only [bind,eval,Realize,realize_rename,under]

def mem (i : Fin n) (j : Fin n ⊕ M) : Code M n := ⟨2,.mem 0 1,![.inl i,j]⟩

def rel (a : M) (i j : Fin n) : Code M n := ⟨3,edge 0 1 2,![.inr a,.inl i,.inl j]⟩

def maps (i : Fin n) (a b : M) : Code M n := ⟨3,mapsTo 0 1 2,![.inl i,.inr a,.inr b]⟩

theorem eval_mem (i : Fin n) (j : Fin n ⊕ M) :
    eval E c v (mem i j) ↔ E (v i) (Sum.elim v c j) := by
  rw [eval,mem,Realize]
  rfl

variable [SetModel N]

theorem eval_rel (a : M) (i j : Fin n) :
    eval SetModel.E c v (rel a i j) ↔ pr (v i) (v j) ε c a := by
  rw [eval,rel,rd_edge']
  rfl

theorem eval_maps (i : Fin n) (a b : M) :
    eval SetModel.E c v (maps i a b) ↔ IsMap (v i) (c a) (c b) := by
  rw [eval,maps,rd_mapsTo']
  rfl

end Code
end Puente.Fragment
