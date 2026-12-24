import Certificado.Solovay
import Certificado.Etiquetas

/-! Fixed-length tuples in an arbitrary model. Only the length is a
standard numeral. No assumption is made on its omega. -/
namespace Puente
open StdTypes
noncomputable section

variable {M A B Z : Type} [SetModel M] [Cod M A] [Cod M B] [Cod M Z] {n m : ℕ}

namespace Tuples
variable (M) in
def tuple (x : Fin n → A) : Fn M (Fin n) A := ⟨x,finite_map x⟩

scoped instance cTuple : Cod M (Fin n → A) := via M (tuple (M := M) (n := n) (A := A))
  ⟨fun _ _ h => congrArg Fn.toFun h,fun x => ⟨x.toFun,rfl⟩⟩

scoped instance sTuple [Small M A] : Small M (Fin n → A) :=
  Small.of_mem (all M (Fn M (Fin n) A)) fun t => mem_all (tuple M t)
end Tuples

open Tuples

theorem Df.tuple_get {x : Z → Fin n → A} {i : Z → Fin n}
    (dx : Df M x) (di : Df M i) : Df M (fun z => x z (i z)) :=
  Df.app (F := fun z => tuple M (x z)) dx di

theorem Df.tuple {x : Z → Fin n → A} (d : ∀ i, Df M (fun z => x z i)) : Df M x := by
  refine Df.of_graph (Df.congrP (Df.finite_all (p := fun z : Z × (Fin n → A) => fun i =>
    z.2 i = x z.1 i) (fun i => Df.eq (Df.tuple_get Df.snd' (Df.const _)) ((d i).comp Df.fst'))) ?_)
  exact fun _ => ⟨fun e i => congrFun e i,fun e => funext e⟩

theorem Df.precompose {x : Z → Fin n → A} (d : Df M x) (e : Fin m → Fin n) :
    Df M (fun z => x z ∘ e) := Df.tuple fun _ => d.tuple_get (Df.const _)

theorem Df.postcompose {x : Z → Fin n → A} (d : Df M x) {f : A → B} (df : Df M f) :
    Df M (fun z => f ∘ x z) := Df.tuple fun _ => df.comp (d.tuple_get (Df.const _))

theorem Df.evalTuple [Small M A] {x : Z → Fin n → A} (d : Df M x)
    {f : Z → Fn M A B} (df : Df M f) :
    Df M (fun z => (f z).toFun ∘ x z) := Df.tuple fun _ => df.app (d.tuple_get (Df.const _))

@[fun_prop] theorem Df.snocTuple {x : Z → Fin n → A} {b : Z → A} (d : Df M x) (db : Df M b) :
    Df M (fun z => (Fin.snoc (x z) (b z) : Fin (n+1) → A)) := by
  apply Df.tuple
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact db
  · simp only [Fin.snoc_castSucc]; exact d.tuple_get (Df.const _)

namespace Tuples
def read (x : Fin n → A) (i : Fin n) := x i
def image [Small M A] (f : Fn M A B) (x : Fin n → A) := f.toFun ∘ x

@[fun_prop] theorem read_df {x : Z → Fin n → A} {i : Z → Fin n}
    (dx : Df M x) (di : Df M i) : Df M (fun z => read (x z) (i z)) := dx.tuple_get di
@[fun_prop] theorem image_df [Small M A] {x : Z → Fin n → A} {f : Z → Fn M A B}
    (df : Df M f) (dx : Df M x) : Df M (fun z => image (f z) (x z)) := dx.evalTuple df
end Tuples

theorem tuple_le [Small M A] {k : Ic M} (h : Ic.omega M ≤ k) (s : Ic.mk M A ≤ k) (n : ℕ) :
    Ic.mk M (Fin n → A) ≤ k := by
  induction n with
  | zero =>
    refine ((Ic.mk_le (β := Om M)).mpr ⟨fun _ => Om.zero,by fun_prop,fun _ _ _ =>
      funext fun i => Fin.elim0 i⟩).trans ((Ic.mk_el _).trans_le h)
  | succ n ih =>
    refine le_trans (b := Ic.mk M ((Fin n → A) × A)) (Ic.mk_le.mpr ?_) (Ic.pair_le h ih s)
    refine ⟨fun z => (z ∘ Fin.castSucc,z (Fin.last n)),(Df.id.precompose _).pair (Df.id.tuple_get (Df.const _)),fun x y e => funext fun i => ?_⟩
    refine Fin.lastCases (congrArg Prod.snd e) (fun j => congrFun (congrArg Prod.fst e) j) i

end
end Puente
