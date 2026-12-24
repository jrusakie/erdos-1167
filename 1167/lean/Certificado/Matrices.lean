import Certificado.Pares
import Certificado.RadoGeneral

/-!
Independent transversals at a singular strong limit.
The two matrices on a pair of rows encode directed incidence between
all columns, in each direction. On a homogeneous set all entries
must vanish because a middle row has more than μ rows on either side.
-/
namespace Puente.Transversal
open StdTypes Set Puente.Partition
noncomputable section
variable {M K W : Type} [SetModel M] [Cod M K] [Small M K]
  [Cod M W] [Small M W] {v t : Ic M} {g : K → t.V → W} {R : W → W → Prop}

abbrev Matrix (M : Type) [SetModel M] (K : Type) [Cod M K] := Fn M (K × K) Prop

structure ArithmeticAt (t : Ic M) : Prop where
  high : Ic.omega M < t
  strong : ∀ i, i < t → i.exp < t
  sch : t.exp = t.succ

theorem tail_large (hi : Ic.omega M < t) (x : t.V) : num M (fun y => x < y) = t := by
  refine le_antisymm ((num_le (by fun_prop)).trans_eq (Ic.mk_V _)) ?_
  by_contra! h
  have sm := num_union hi (by fun_prop) (by fun_prop) (Ic.le_small hi x) h
  have big := num_mono (M := M) (p := fun _ : t.V => True) (q := fun y => y ≤ x ∨ x < y)
    (by fun_prop) (by fun_prop) (fun y _ => le_or_gt y x)
  rw [num_all,Ic.mk_V] at big
  exact (not_le.mpr sm) big

theorem square_bound (hi : Ic.omega M ≤ v) (sm : Ic.mk M K ≤ v) :
    Ic.mk M (Matrix M K × Matrix M K) ≤ v.exp := by
  have one : Ic.mk M (Matrix M K) ≤ v.exp := by
    unfold Matrix
    rw [← Ic.exp_mk]
    exact Ic.exp_mono (Ic.pair_le hi sm sm)
  exact Ic.pair_le (hi.trans (Ic.lt_exp v).le) one one

def Directed (R : W → W → Prop) (g : K → t.V → W) (x y : t.V) (a : K × K) :=
  R (g a.1 x) (g a.2 y)

omit [Small M W] in
theorem rows (lc : ArithmeticAt t) (hi : Ic.omega M ≤ v) (vt : v < t)
    (sm : Ic.mk M K ≤ v) (dg : Df M (fun z : K × t.V => g z.1 z.2))
    (dR : Df M (fun z : W × W => R z.1 z.2)) :
    ∃ (e : v.succ.succ.V → t.V) (A B : Matrix M K), Df M e ∧ StrictMono e ∧
      ∀ x y, x < y → ∀ i j, (R (g i (e x)) (g j (e y)) ↔ A (i,j)) ∧
        (R (g i (e y)) (g j (e x)) ↔ B (i,j)) := by
  let m (x y : t.V) : Matrix M K := ⟨Directed R g x y,by unfold Directed; fun_prop⟩
  have dm : Df M (fun z : t.V × t.V => m z.1 z.2) := by
    unfold m; apply Df.lam; unfold Directed; fun_prop
  obtain ⟨e,⟨A,B⟩,de,me,h⟩ := ER.pairs (hi.trans (Ic.lt_exp v).le)
    (square_bound hi sm) ((lc.strong _ (lc.strong _ vt)).trans_eq (Ic.mk_V _).symm)
    (f := fun x y => (m x y,m y x)) (by fun_prop)
  obtain ⟨s,ds,ms⟩ := IWO.copy (show v.succ.succ ≤ Ic.mk M v.exp.succ.V from
    (Ic.succ_mono (Ic.succ_le.mpr (Ic.lt_exp _))).trans_eq (Ic.mk_V _).symm)
  refine ⟨e ∘ s,A,B,de.comp ds,me.comp ms,?_⟩
  intro x y l i j
  have eq := h _ _ (ms l)
  exact ⟨iff_of_eq (congrFun (congrArg Fn.toFun (congrArg Prod.fst eq)) (i,j)),
    iff_of_eq (congrFun (congrArg Fn.toFun (congrArg Prod.snd eq)) (i,j))⟩

theorem independent (lc : ArithmeticAt t) (hi : Ic.omega M ≤ v) (vt : v < t)
    (sm : Ic.mk M K ≤ v) (dg : Df M (fun z : K × t.V => g z.1 z.2))
    (inj : ∀ i, Function.Injective (g i))
    (dR : Df M (fun z : W × W => R z.1 z.2)) (bd : ∀ y, num M (fun x => R x y) ≤ v) :
    ∃ a : K → t.V, Df M a ∧ ∀ i j, i ≠ j → ¬ R (g i (a i)) (g j (a j)) := by
  obtain ⟨e,A,B,de,me,h⟩ := rows lc hi vt sm dg dR
  let p : v.succ.succ.V := ⟨v.succ.val,v.succ.lt_succ⟩
  have inf := (hi.trans v.lt_succ.le).trans_lt v.succ.lt_succ
  have left (i j : K) (l : A (i,j)) : False := by
    have le := num_inj (p := fun x => x < p) (q' := fun x => R x (g j (e p)))
      (by fun_prop) (by fun_prop) (f := fun x => g i (e x)) (by fun_prop)
      (fun x lt => (h _ _ lt i j).1.mpr l) (fun _ _ _ _ eq => me.injective (inj i eq))
    exact (not_le.mpr v.lt_succ) ((Ic.seg_at v.succ.lt_succ).ge.trans (le.trans (bd _)))
  have right (i j : K) (r : B (i,j)) : False := by
    have le := num_inj (p := fun x => p < x) (q' := fun x => R x (g j (e p)))
      (by fun_prop) (by fun_prop) (f := fun x => g i (e x)) (by fun_prop)
      (fun x lt => (h _ _ lt i j).2.mpr r) (fun _ _ _ _ eq => me.injective (inj i eq))
    exact (not_le.mpr (v.lt_succ.trans v.succ.lt_succ))
      ((tail_large inf p).ge.trans (le.trans (bd _)))
  obtain ⟨s,ds,is⟩ := Ic.mk_le.mp ((sm.trans (v.lt_succ.trans v.succ.lt_succ).le).trans_eq
    (Ic.mk_V _).symm)
  refine ⟨fun i => e (s i),by fun_prop,?_⟩
  intro i j ne rel
  rcases lt_or_gt_of_ne (is.ne ne) with l|l
  · exact left i j ((h _ _ l i j).1.mp rel)
  · exact right i j ((h _ _ l i j).2.mp rel)

end
end Puente.Transversal
