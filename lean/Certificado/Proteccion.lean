import Certificado.Intermedio

/-! Initial segments of the old critical ordinal control all new small sets. -/
namespace Puente
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P : Type} [SetModel M] [Cod M A] [Small M A] [Cod M P] [Small M P]
  [Preorder P] [DfOrder M P] {G : GenericFilter P} [Fact (Gen M G)] {k : Ic M}

abbrev Below {k : Ic M} (b : k.V) := {x : k.V // x < b}

theorem Ic.below_lt (b : k.V) : Ic.mk M (Below b) < k := by
  rw [← num_sub]
  exact Ic.V_lt b

theorem cover_any {I : Type} [Cod (Ext M G) I] [Small (Ext M G) I]
    (hi : Ic.omega M ≤ k) (l : Ic.mk (Ext M G) I < target G k) :
    ∃ b : k.V, Emb (Ext M G) I (Ck M G (Below b)) := by
  rcases isEmpty_or_nonempty I with e|e
  · exact ⟨(k.V_pos hi).some,Emb.of_empty e.false⟩
  · exact target_covers G l

theorem NoFold.upper (h : NoFold G k) (hi : Ic.omega M < k) : Ic.omega (Ext M G) < target G k :=
  (om_eq G).symm.trans_lt (h (Om M) ((Ic.mk_el _).trans_lt hi))

namespace Prepare.Schedule
variable {c : Schedule M} {U : GenericFilter c.Cond} [Countable M] [Fact (Gen M U)]
  {F : GenericFilter c.Low} [Fact (Gen M F)] {X : Type} [Cod M X] [Small M X]

omit [Countable M] in
theorem Projects.noFold (h : Projects U F) (e : NoFold U c.k) : NoFold F c.k := by
  intro B _ _ l
  exact Ic.mk_lt.mpr fun w => Ic.mk_lt.mp (e B l) (h.emb w)

omit [Countable M] in
theorem Projects.short (h : Projects U F) (e : NoFold U c.k)
    {p : Ck M F A → Prop} (d : Df (Ext M F) p) (m : num (Ext M F) p < target F c.k) :
    num (Ext M U) (fun x : Ck M U A => p (up (dn x))) < target U c.k := by
  by_cases g : ∃ x, p x
  · have : Fact (Df (Ext M F) p) := ⟨d⟩
    rw [num_sub] at m
    obtain ⟨b,w⟩ := cover_any c.high.inf m
    obtain ⟨x,hx⟩ := g
    obtain ⟨f,_,_⟩ := w
    have : Nonempty (Ck M F (Below b)) := ⟨f ⟨x,hx⟩⟩
    obtain ⟨u,i⟩ := num_bound d (B := Ck M F (Below b)) (num_sub.trans_le
      (Ic.mk_le.mpr ⟨f,by assumption,by assumption⟩))
    refine (bound_num (h.pred d) (h.map u.df) ?_).trans_lt (e _ (Ic.below_lt b))
    intro x hx y hy w
    rw [Ck.ext_iff] at w
    have t := i (up (dn x)) hx (up (dn y)) hy (Ck.ext w)
    exact Ck.ext (congrArg (Ck.dn (M := M) (G := F)) t)
  · exact (num_empty (fun _ z => g ⟨_,z⟩) _).trans_lt (e.upper c.high.uncountable)

end Prepare.Schedule
end
end Puente
