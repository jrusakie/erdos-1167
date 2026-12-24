import Fragmento.Grado
import Fragmento.Herencia

/-!
Relativize any *fixed* object formula to an internal class. The
recursion is external on the syntax. In particular this lemma is not
a truth predicate inside the set model.
-/
namespace Puente.Bounded.Slice
open OAI.PartitionConsistency Formula
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {n : ℕ}

def eval (w : M → Prop) {n : ℕ} (v : Fin n → M) : Formula n → Prop
  | .bot => False
  | .mem i j => v i ε v j
  | .equal i j => v i = v j
  | .imp p q => eval w v p → eval w v q
  | .conj p q => eval w v p ∧ eval w v q
  | .disj p q => eval w v p ∨ eval w v q
  | .all p => ∀ x, w x → eval w (Fin.snoc v x) p
  | .ex p => ∃ x, w x ∧ eval w (Fin.snoc v x) p

theorem snoc_df {v : A → Fin n → M} {x : A → M}
    (d : ∀ i, Df M (fun a => v a i)) (e : Df M x) :
    ∀ i : Fin (n+1), Df M (fun a => (Fin.snoc (v a) (x a) : Fin (n+1) → M) i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact e
  · simp only [Fin.snoc_castSucc]; exact d _

theorem definable (φ : Formula n) {w : A → M → Prop}
    (hw : Df M (fun z : A × M => w z.1 z.2)) {v : A → Fin n → M}
    (hv : ∀ i, Df M (fun a => v a i)) : Df M (fun a => eval (w a) (v a) φ) := by
  induction φ generalizing A with
  | bot => exact Df.const False
  | mem i j => exact (hv i).mem (hv j)
  | equal i j => exact (hv i).eq (hv j)
  | imp p q a b => exact (a hw hv).imp (b hw hv)
  | conj p q a b => exact (a hw hv).and (b hw hv)
  | disj p q a b => exact (a hw hv).or (b hw hv)
  | @all m p a =>
    refine Df.all (p := fun c x => w c x → eval (w c) (Fin.snoc (v c) x) p) (hw.imp ?_)
    exact a (A := A × M) (w := fun z => w z.1) (v := fun z => Fin.snoc (v z.1) z.2)
      (hw.comp (f := fun z : (A × M) × M => (z.1.1,z.2)) (by fun_prop))
      (snoc_df (v := fun z : A × M => v z.1) (fun i => (hv i).comp Df.fst') Df.snd')
  | @ex m p a =>
    refine Df.ex (p := fun c x => w c x ∧ eval (w c) (Fin.snoc (v c) x) p) (hw.and ?_)
    exact a (A := A × M) (w := fun z => w z.1) (v := fun z => Fin.snoc (v z.1) z.2)
      (hw.comp (f := fun z : (A × M) × M => (z.1.1,z.2)) (by fun_prop))
      (snoc_df (v := fun z : A × M => v z.1) (fun i => (hv i).comp Df.fst') Df.snd')

theorem map_snoc {B C : Type} (f : B → C) (v : Fin n → B) (x : B) :
    f ∘ Fin.snoc v x = Fin.snoc (f ∘ v) (f x) := by
  funext i
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp

def rel (Y : M) (a b : El Y) := a.val ε b.val

theorem interpret {Y : M} (φ : Formula n) (v : Fin n → El Y) :
    Realize (rel Y) v φ ↔ eval (fun a => a ε Y) (Subtype.val ∘ v) φ := by
  induction φ with
  | bot => exact Iff.rfl
  | mem => exact Iff.rfl
  | equal => exact Subtype.ext_iff
  | imp p q a b => exact imp_congr (a v) (b v)
  | conj p q a b => exact and_congr (a v) (b v)
  | disj p q a b => exact or_congr (a v) (b v)
  | all p a =>
    simp only [Realize,eval,a,map_snoc]
    exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h _ x.property⟩
  | ex p a =>
    simp only [Realize,eval,a,map_snoc]
    exact ⟨fun ⟨x,hx⟩ => ⟨_,x.property,hx⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩

theorem global (φ : Formula n) (v : Fin n → M) :
    Realize SetModel.E v φ ↔ eval (fun _ => True) v φ := by
  induction φ with
  | bot | mem | equal => exact Iff.rfl
  | imp p q a b => exact imp_congr (a v) (b v)
  | conj p q a b => exact and_congr (a v) (b v)
  | disj p q a b => exact or_congr (a v) (b v)
  | all p a => simp only [Realize,eval,a,true_implies]
  | ex p a => simp only [Realize,eval,a,true_and]

theorem real_df {Y : M} (φ : Formula n) {v : A → Fin n → El Y}
    (hv : ∀ i, Df M (fun a => (v a i).val)) :
    Df M (fun a => Realize (rel Y) (v a) φ) :=
  (definable φ (v := fun a => Subtype.val ∘ v a) (w := fun _ x => x ε Y) (by fun_prop)
    hv).congrP fun _ => interpret _ _

end
end Puente.Bounded.Slice

