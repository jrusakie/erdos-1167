import Certificado.Evaluacion

/-!
Turning simultaneous names back into terminal terms. A single term is
used for each member of an old small index type. No name is chosen in
the ground model as a function of the generic.
-/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M B : Type} [SetModel M] [Cod M B] [Small M B]

theorem Ic.card_img {f : B → M} (df : Df M f) : Ic.card (img f) ≤ Ic.mk M B := by
  rw [← Ic.mk_el,Ic.mk_le]
  refine Emb.of_surj (g := fun b => (⟨f b,(mem_img df).mpr ⟨b,rfl⟩⟩ : El (img f)))
    (by fun_prop) fun a => ?_
  obtain ⟨b,h⟩ := (mem_img df).mp a.property
  exact ⟨b,Subtype.ext h.symm⟩

namespace Prepare.Schedule
open Tables
variable {c : Schedule M} (t : Table M c.Low B (c.Points × Prop))

def term (i : B) : M :=
  compr (fun z : c.Low × c.Points × Prop => (t.row i).forces z.1 z.2)

omit [Small M B] in
theorem term_data : Df M (fun z : B × c.Low × c.Points × Prop =>
    (t.row z.1).forces z.2.1 z.2.2) :=
  t.df.comp (f := fun z : B × c.Low × c.Points × Prop => (z.1,z.2.2,z.2.1)) (by fun_prop)

omit [Small M B] in
theorem term_at (i : B) : Df M (fun z : c.Low × c.Points × Prop => (t.row i).forces z.1 z.2) :=
  Df.sec (f := fun i (z : c.Low × c.Points × Prop) => (t.row i).forces z.1 z.2) (term_data t) i

omit [Small M B] in
theorem term_df : Df M (term t) := Df.compr (term_data t)

omit [Small M B] in
theorem term_pool (i : B) : term t i ε pool (c.L c.last) (c.W c.last) := by
  refine mem_pool.mpr ⟨?_,.inr ?_⟩
  · intro a e
    obtain ⟨⟨r,x,b⟩,rfl,_⟩ := (mem_compr (term_at t i)).mp e
    exact pr_mem r.property (pr_mem x.property (mem_all b))
  let R (a : El (term t i)) (r : c.Low) :=
    ∃ z : c.Points × Prop, a.val = cd (r,z)
  have m (a : El (term t i)) (r : c.Low) (z : c.Points × Prop)
      (e : a.val = cd (r,z)) : (t.row i).forces r z := by
    obtain ⟨⟨u,v⟩,q,b⟩ := (mem_compr (term_at t i)).mp a.property
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (cd_inj.mp (q.symm.trans e))
    exact b
  obtain ⟨f,df,h⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) (by
    intro a
    obtain ⟨⟨r,z⟩,e,_⟩ := (mem_compr (term_at t i)).mp a.property
    exact ⟨r,z,e⟩)
  refine Ic.card_le.mpr ⟨fun a => ⟨(f a).val,(f a).property⟩,by fun_prop,?_⟩
  intro a b eq
  have l : f a = f b := Low.ext (congrArg (fun r : El (c.L c.last) => r.val) eq)
  obtain ⟨v,u⟩ := h a
  obtain ⟨w,g⟩ := h b
  rw [l] at u
  exact Subtype.ext (u.trans (by rw [(t.row i).func (m _ _ _ u) (m _ _ _ g),g]))

omit [Small M B] in
theorem term_fires (i : B) (r : c.Low) (x : c.Points) (b : Prop) :
    fires (c.L c.last) (term t i) r.val x.val b ↔ (t.row i).forces r (x,b) := by
  constructor
  · rintro ⟨s,hs,l,g⟩
    exact (t.row i).mono (show r ≤ (⟨s,hs⟩ : c.Low) from l)
      ((cd_mem_compr (term_at t i) (a := (⟨s,hs⟩,x,b))).mp g)
  · intro l
    exact ⟨_,r.property,incl.refl _,(cd_mem_compr (term_at t i) (a := (r,x,b))).mpr l⟩

omit [Small M B] in
theorem term_hit (F : GenericFilter c.Low) (i : B) (z : Bits F) :
    reports F (term t i) z ↔ t.Hit F i (dn z.1,z.2) :=
  exists_congr fun r => and_congr_right fun _ => term_fires t i r (dn z.1) z.2

variable {F : GenericFilter c.Low} [Fact (Gen M F)]

theorem terms [Countable M] {f : Ck M F B → Bits F} (d : Df (Ext M F) f) :
    ∃ a : B → M, Df M a ∧ (∀ i, a i ε pool (c.L c.last) (c.W c.last)) ∧
      ∀ i z, reports F (a i) z ↔ z = f (up i) := by
  let v : New M F B (c.Points × Prop) := ⟨_, Df.encodeBit.comp d⟩
  obtain ⟨_,_,u,_,_,_,w⟩ := onto v
  refine ⟨term u,term_df u,term_pool u,fun i z => ?_⟩
  rw [term_hit,w]
  exact ⟨fun h => Prod.ext (Ck.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd c.Points Prop) h),
    fun h => h.symm ▸ rfl⟩

end Prepare.Schedule
end
end Puente
