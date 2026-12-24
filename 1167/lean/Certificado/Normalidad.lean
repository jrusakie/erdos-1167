import Certificado.Reenvio

/-! Transport of the normal measure, including diagonal families and the
smallness of its typical members. -/
namespace Puente.Prepare.Schedule
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {F : GenericFilter c.Low} [hF : Fact (Gen M F)] {U : GenericFilter c.Cond}
  [hU : Fact (Gen M U)] {H : GenericFilter (Upper F)} [hH : Fact (Gen (Ext M F) H)]

namespace Factor
variable (h : Factor U F H) {D : Filter (Ck M U A)}
include h

theorem up_map {f : Ck M U A → Ck M U B} (d : Df (Ext M U) f) :
    Df (Second H) (fun x : Twice H A => (across (f (down x)) : Twice H B)) :=
  Df.of_graph ((h.up_rel (R := fun x y => y = f x) (by fun_prop)).congrP fun z => by
    simp only [down,across,Ck.ext_iff])

theorem short (e : NoFold U c.k) {p : Ck M U A → Prop} (d : Df (Ext M U) p)
    (l : num (Ext M U) p < target U c.k) :
    num (Second H) (fun z : Twice H A => p (down z)) < finalK H := by
  by_cases a : ∃ x, p x
  · have : Fact (Df (Ext M U) p) := ⟨d⟩
    rw [num_sub] at l
    obtain ⟨b,w⟩ := cover_any c.high.inf l
    obtain ⟨x,hx⟩ := a
    have : Nonempty (Ck M U (Below b)) := ⟨w.choose ⟨x,hx⟩⟩
    obtain ⟨f,i⟩ := num_bound d (B := Ck M U (Below b)) (num_sub.trans_le (Ic.mk_le.mpr w))
    refine (bound_num (h.up_pred d) (h.up_map f.df) ?_).trans_lt
      (h.noFold e _ (h.nf _ (Ic.below_lt b)))
    intro x hx y hy g
    have t : f (down x) = f (down y) := by simpa only [across,Ck.ext_iff] using g
    have r := i (down x) hx (down y) hy t
    simpa only [down,Ck.ext_iff] using r
  · exact (num_empty (fun _ z => a ⟨_,z⟩) _).trans_lt
      ((h.noFold e).upper (h.nf.upper c.high.uncountable))

theorem normal (e : NoFold U c.k) {s : Ck M U A → Ck M U B → Prop}
    (v : Normal (target U c.k) D s) :
    Normal (finalK H) (Filter.map (across (H := H)) D)
      (fun z x => s (down z) (down x) : Twice H A → Twice H B → Prop) := by
  refine ⟨h.ultra e v.toUltra,h.up_rel (R := s) v.ds,?_,fun b => v.fine (down b),?_⟩
  · exact v.small.mono fun a g => h.short e (v.ds.sec a) g
  · intro p d l
    have m := v.diag (fun b a => p (across b) (across a)) (h.down_rel (R := p) d)
      (fun b => l (across b))
    exact m.mono fun _ g b => g (down b)

theorem supported [Countable M] (u : Super c.k) (l : c.k ≤ Ic.mk M A)
    {n : ℕ} (a : Ic.mk M A ≤ c.k.beth.tower n) : Supports (finalK H) (Twice H A) := by
  obtain ⟨e,_,v⟩ := full_control U u l a
  exact (h.normal e v).supports

end Factor
end
end Puente.Prepare.Schedule
