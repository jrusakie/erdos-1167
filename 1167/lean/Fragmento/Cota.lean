import Fragmento.Cabida
import Fragmento.Potencias

/-!
For the final step, 18 powers above k suffice already in the ground
model provided the small singular is chosen there. This is an upper
bound. The proof does not claim optimality.
-/
namespace Puente.Bounded.Finite
open Prepare Prepare.Schedule Checked OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M}

theorem at_power [Countable M] {c : Schedule M} {F : GenericFilter c.Low}
    [Fact (Gen M F)] {U : GenericFilter c.Cond} [Fact (Gen M U)]
    {H : GenericFilter (Upper F)} [Fact (Gen (Ext M F) H)]
    (a : (target F c.k).Inacc) (i : 1 ≤ c.depth)
    (h : Factor U F H) (z : Carried U (Size c)) :
    PartialSC (Factor.finalK H) (Factor.finalK H).exp := by
  have count : Countable (Ext M F) :=
    Function.Surjective.countable (f := vl F) (fun x => (vl_surj x).imp fun _ h => h.symm)
  have p : (Factor.finalK H).exp = target H ((target F c.k).tower c.depth) := by
    have e := site_size F
    obtain ⟨n,d⟩ : ∃ n, c.depth = n+1 := ⟨c.depth-1,by omega⟩
    rw [d,Ic.tower_succ] at e ⊢
    exact cohen_power a (Ic.tower_ge _ _) e H
  have l : (Factor.finalK H).exp ≤ Ic.mk (Second H) (Twice H (Size c).V) := by
    rw [p]
    apply lift_le H
    rw [Ic.mk_V]
    exact tower_up F c.k c.high.inf (n := 0)
      (by rw [Ic.tower_zero]; exact c.low_size) c.depth |>.trans
        (lift_le F (by rw [Ic.mk_V,Ic.mk_V,Nat.zero_add]))
  obtain ⟨e,_,v⟩ := z
  exact ⟨(h.noFold e).upper a.uncountable,fun _ _ _ a => (h.normal e v).supports.mono (a.trans l)⟩

theorem prepared [Countable M] (c : Schedule M) (i : 1 ≤ c.depth)
    (u : PartialSC c.k (c.k.tower (c.depth+1))) :
    ∃ (F : GenericFilter c.Low) (_ : Fact (Gen M F)), NoFold F c.k ∧ (target F c.k).Inacc ∧
    ∃ (H : GenericFilter (Upper F)) (_ : Fact (Gen (Ext M F) H)),
    NoFold H (target F c.k) ∧ (Factor.finalK H).Inacc ∧
    PartialSC (Factor.finalK H) (Factor.finalK H).exp := by
  obtain ⟨V,_,g⟩ := exists_gen M (default : c.Cond)
  have : Fact (Gen M V) := ⟨g⟩
  let E := lowerFilter V
  have f : Fact (Gen M E) := ⟨lower_gen g⟩
  have p : Projects V E := fun _ => Iff.rfl
  have z : Carried V (Size c) := Finite.carry i u
  have d := p.noFold z.1
  let J := p.upperFilter d
  have j : Fact (Gen (Ext M E) J) := ⟨p.upper_gen d⟩
  have r : Factor V E J := p.factor d
  have b := descent p z (c.k.tower_ge _)
  have a := at_power b i r z
  exact ⟨E,f,d,b,J,j,r.noFold z.1,a.inacc (Ic.lt_exp _).le,a⟩

end
end Puente.Bounded.Finite
