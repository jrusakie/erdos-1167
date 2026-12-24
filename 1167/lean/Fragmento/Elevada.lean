import Fragmento.Pequena
import Fragmento.Regreso

/-!
Preserving an arbitrary higher supercompact by a small partial order.
This uses covering for a general new set and reconstructs the measure
on its entire new power set.
-/
namespace Puente.Bounded
open Erdos1167.Certificate OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M P : Type} [SetModel M] [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
  {k Ω : Ic M}

theorem super_realized (u : Super Ω) : Internal.Supercompact SetModel.E Ω.set := by
  refine ⟨⟨_,Reading.omega_iff.mpr rfl,below.mpr ?_⟩,fun X => realize_support.mp ?_⟩
  · rw [Ic.card_set]; exact u.uncountable
  rw [Ic.card_set]
  obtain ⟨_,m⟩ := u.localMeasure X
  exact m.supports

theorem small_super [Countable M] (u : Super Ω) (s : Ic.mk M P < Ω)
    (G : GenericFilter P) [Fact (Gen M G)] : NoFold G Ω ∧ Super (target G Ω) := by
  have g : PartialSC Ω (Ω.tower 0) := by
    refine ⟨u.uncountable,fun B _ _ _ => ?_⟩
    obtain ⟨_,m⟩ := u.on B
    exact m.supports
  have nf := (small_preserves g s G).1
  refine ⟨nf,nf.upper u.uncountable,fun X => Supports.measure ?_⟩
  obtain ⟨B,hB⟩ := exists_cover X
  let r := max Ω (Ic.mk M (El B))
  have a : Ω ≤ Ic.mk M r.V := (le_max_left _ _).trans_eq (Ic.mk_V _).symm
  have b : Ic.mk M (El B) ≤ Ic.mk M r.V := (le_max_right _ _).trans_eq (Ic.mk_V _).symm
  obtain ⟨_,m⟩ := u.on r.V
  obtain ⟨D,v⟩ := m.supports
  obtain ⟨act⟩ := trivialAction v.toUltra s
  have dt : Df M (fun x : Fn M r.V Prop × r.V => x.1 x.2) := by fun_prop
  have z := act.normal G u.uncountable.le a v (t := fun x y => x y) dt Df.id
  exact z.supports.mono ((Ic.mk_le.mpr hB).trans (lift_le G b))

/-- The parameter allows the same construction to start from a
finite degree alone or below a specified larger supercompact. -/
def Above (b : Prop) (k : Ic M) := b → ∃ Ω, Super Ω ∧ k < Ω

theorem Above.lift [Countable M] {b : Prop} (h : Above b k)
    (G : GenericFilter P) [Fact (Gen M G)] {n : ℕ} (size : Ic.mk M P ≤ k.tower n) :
    Above b (target G k) := by
  intro t
  obtain ⟨Ω,u,l⟩ := h t
  obtain ⟨nf,m⟩ := small_super u (size.trans_lt (Ic.tower_bound u.inacc l n)) G
  exact ⟨_,m,nf _ ((Ic.mk_V _).trans_lt l)⟩

end
end Puente.Bounded

