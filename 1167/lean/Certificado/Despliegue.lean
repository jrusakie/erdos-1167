import Certificado.Cohen

/-! Interpretation of terminal terms in the lower extension. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P X : Type} [SetModel M] [Cod M A] [Small M A] [Cod M P] [Small M P]
  [Preorder P] [DfOrder M P] {F : GenericFilter P} [Fact (Gen M F)]

theorem Df.bit : Df (Ext M F) (fun x : Ck M F Prop => dn x) := Df.pred (G := F) (S := fun x : Prop => x) Df.id

theorem Df.checkBit : Df (Ext M F) (fun x : Prop => (up x : Ck M F Prop)) :=
  Df.of_graph ((Df.eq (Df.bit.comp (f := fun z : Prop × Ck M F Prop => z.2)
    (by fun_prop)) (by fun_prop : Df (Ext M F) (fun z : Prop × Ck M F Prop => z.1))).congrP
    fun _ => by simp only [Ck.ext_iff])

theorem Df.encodeBit :
    Df (Ext M F) (fun z : Ck M F A × Prop => (up (dn z.1,z.2) : Ck M F (A × Prop))) :=
  Df.pr₂.comp ((show Df (Ext M F) (fun z : Ck M F A × Prop => z.1) from by fun_prop).pair
    (Df.checkBit.comp (f := fun z : Ck M F A × Prop => z.2) (by fun_prop)))

theorem Df.decodeBit :
    Df (Ext M F) (fun z : Ck M F (A × Prop) => ((up (dn z).1 : Ck M F A),(dn z).2)) :=
  (Df.lift (f := fun z : A × Prop => z.1) (by fun_prop)).pair
    (Df.bit.comp (Df.lift (f := fun z : A × Prop => z.2) (by fun_prop)))

namespace Prepare.Schedule
variable {c : Schedule M} (F : GenericFilter c.Low) [hF : Fact (Gen M F)]

abbrev Points (c : Schedule M) := El (c.W c.last)
abbrev Site := Ck M F c.Points
abbrev Bits := Site F × Prop
abbrev Upper := Cohen (target F c.k) (Site F)

def reports (t : M) (z : Bits F) :=
  ∃ r, Gm F r ∧ fires (c.L c.last) t r.val (dn z.1).val z.2

def graph (p : c.Cond) (z : Bits F) :=
  ∃ t, t ε row p.val c.k ∧ reports F t z

theorem reports_df (R : M) :
    Df (Ext M F) (fun z : Ck M F (El R) × Bits F => reports F (dn z.1).val z.2) := by
  have d := Df.gen₂ (G := F) (S := fun (t : El R) (y : c.Points × Prop) (r : c.Low) =>
    fires (c.L c.last) t.val r.val y.1.val y.2) (by fun_prop)
  have g := d.comp (Df.pair (f := fun z : Ck M F (El R) × Bits F => z.1)
    (by fun_prop) ((Df.encodeBit (F := F) (A := c.Points)).comp (f := fun z : Ck M F (El R) × Bits F => z.2) (by fun_prop)))
  exact g

theorem graph_df :
    Df (Ext M F) (fun z : Ck M F c.Cond × Bits F => graph F (dn z.1) z.2) := by
  have d := Df.gen₂ (G := F) (S := fun (p : c.Cond) (y : c.Points × Prop) (r : c.Low) =>
    c.Emits p.val c.last r.val y.1.val y.2) (by fun_prop)
  refine (d.comp (Df.pair (f := fun z : Ck M F c.Cond × Bits F => z.1)
    (by fun_prop) ((Df.encodeBit (F := F) (A := c.Points)).comp (f := fun z : Ck M F c.Cond × Bits F => z.2)
      (by fun_prop)))).congrP fun z => ?_
  constructor
  · rintro ⟨t,l,r,g,w⟩
    exact ⟨r,g,t,l,w⟩
  · rintro ⟨r,g,t,l,w⟩
    exact ⟨t,l,r,g,w⟩

theorem assigned_df :
    Df (Ext M F) (fun z : Ck M F c.Cond => Gm F (cut (dn z))) :=
  Df.gm.comp (Df.lift (G := F) (f := @cut M _ c) (by fun_prop))

variable {F} {p q : c.Cond} {z y : Bits F} {t u : M}

omit hF in
theorem consistent (g : Gm F (cut p)) (l : t ε row p.val c.k) (m : u ε row p.val c.k)
    (a : reports F t z) (b : reports F u y) :
    (t = u → z = y) ∧ (z.1 = y.1 → z.2 = y.2) := by
  obtain ⟨r,hr,w⟩ := a
  obtain ⟨s,hs,v⟩ := b
  obtain ⟨i,hi,ir,is'⟩ := hr.dir hs
  obtain ⟨j,_,ji,jp⟩ := hi.dir g
  obtain ⟨x,b⟩ := p.property.check c.last _ j.property jp _ l _ m _ (dn z.1).property
    _ (dn y.1).property _ _ (w.mono (ji.trans ir)) (v.mono (ji.trans is'))
  refine ⟨fun e => Prod.ext (Ck.ext (Subtype.ext (x e))) (b (x e)),fun e => ?_⟩
  exact b (congrArg (fun a : Site F => (dn a).val) e)

omit hF in
theorem graph_mono (e : p ≤ q) (g : graph F q z) : graph F p z := by
  obtain ⟨t,l,w⟩ := g
  exact ⟨t,row_mono e _ _ l,w⟩

end Prepare.Schedule
end
end Puente
