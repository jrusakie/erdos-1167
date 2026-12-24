import Fragmento.Regreso
import Fragmento.Lectura

/-!
Only powersets and a single normal fine measure. `Degree n` measures
the n-th finite iterate P^n(K) over an uncountable K. Multiplication
and successor notation for the base theory are not needed.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula
open Erdos1176.Sent
namespace Erdos1167.Certificate.Finite
open Puente Puente.Bounded
universe u

def layers : ℕ → Formula 2
  | 0 => Local.oneMeasure 0 1
  | n+1 => .ex ((FO.isPow 2 1).conj (rename ![0,2] (layers n)))

def Degree (n : ℕ) : Sentence := .ex (.ex
  ((isOmega 1).conj ((injects 0 1).neg.conj (rename ![0,0] (layers n)))))

/-- The same syntax admits two readings, one for arbitrary models of T
and one for the ambient set universe. -/
theorem layers_iff {D : Type*} (e : D → D → Prop)
    (P : D → D) (A : D → D → Prop)
    (hp : ∀ v : Fin 3 → D, Realize e v (FO.isPow 2 1) ↔ v 2 = P (v 1))
    (ha : ∀ v : Fin 2 → D, Realize e v (Local.oneMeasure 0 1) ↔ A (v 0) (v 1))
    (n : ℕ) (v : Fin 2 → D) :
    Realize e v (layers n) ↔ A (v 0) (P^[n] (v 1)) := by
  induction n generalizing v with
  | zero => exact ha v
  | succ n ih =>
    rw [layers,Function.iterate_succ_apply]
    simp only [Realize,hp,realize_rename,ih]
    simp [Fin.snoc,Fin.castPred,Fin.castLT]

variable {M : Type} [SetModel M]
local notation "E" => (SetModel.E (M := M))

theorem internalLayers (n : ℕ) (v : Fin 2 → M) :
    Realize E v (layers n) ↔
      Supports (Ic.card (v 0)) (El (Prepare.coords n (v 1))) := by
  apply layers_iff E pow (fun K X => Supports (Ic.card K) (El X))
  · intro w
    rw [FO.Controls.realize_isPow,Reading.pow_iff]
  · intro w
    exact (Local.one_iff E w 0 1).trans realize_support.symm

theorem size (K : M) (n : ℕ) : Ic.card (Prepare.coords n K) = (Ic.card K).tower n := by
  induction n with
  | zero => rw [Ic.tower_zero]; rfl
  | succ n ih =>
    rw [Prepare.coords,Function.iterate_succ_apply',← Ic.exp_eq,Ic.tower_succ,← ih]; rfl

theorem read (n : ℕ) :
    Realize E Fin.elim0 (Degree n) ↔ ∃ k : Ic M, PartialSC k (k.tower n) := by
  have eq : Realize E Fin.elim0 (Degree n) ↔
      ∃ K : M, Ic.omega M < Ic.card K ∧ Supports (Ic.card K) (El (Prepare.coords n K)) := by
    simp only [Degree, Formula.neg, Realize, FO.Controls.realize_isOmega, FO.Controls.realize_injects,
      realize_rename,internalLayers,Reading.omega_iff]
    simp [Fin.snoc, Fin.castLT, Ic.omega, Puente.Bounded.below]
  rw [eq]
  constructor
  · rintro ⟨K,g,v⟩
    refine ⟨_,g,fun A _ _ h => v.mono ?_⟩
    rwa [Ic.mk_el,size]
  · rintro ⟨k,g,v⟩
    refine ⟨k.set,?_⟩
    rw [Ic.card_set]
    exact ⟨g,v _ (by rw [Ic.mk_el,size,Ic.card_set])⟩

theorem models (n : ℕ) :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {Degree n}) ↔
      ∃ (N : Type) (_ : SetModel N) (_ : Countable N) (k : Ic N), PartialSC k (k.tower n) := by
  rw [Internal.world_iff (Degree n) (fun e => Realize e Fin.elim0 (Degree n)) (fun _ => Iff.rfl)]
  constructor
  · rintro ⟨N,c,e,hz,h⟩
    let _ : SetModel N := ⟨e,(Internal.zfc_iff e).mpr hz⟩
    exact ⟨_,inferInstance,c,(read (M := N) n).mp h⟩
  · rintro ⟨N,j,c,v⟩
    exact ⟨N,c,j.E,(Internal.zfc_iff j.E).mp j.ax,(read n).mpr v⟩

end Erdos1167.Certificate.Finite

