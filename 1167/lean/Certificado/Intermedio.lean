import Certificado.Cociente

/-! Working with checked products and the intermediate generic extension. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A B P : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {G : GenericFilter P} [Fact (Gen M G)]

theorem Df.checked {R : Ck M G A → Ck M G B → Prop}
    (d : Df (Ext M G) (fun z : Ck M G A × Ck M G B => R z.1 z.2)) :
    Df (Ext M G) (fun z : Ck M G (A × B) => R (up (dn z).1) (up (dn z).2)) :=
  d.comp ((Df.lift (f := fun z : A × B => z.1) (by fun_prop)).pair
    (Df.lift (f := fun z : A × B => z.2) (by fun_prop)))

theorem Df.unchecked {R : Ck M G (A × B) → Prop} (d : Df (Ext M G) R) :
    Df (Ext M G) (fun z : Ck M G A × Ck M G B => R (up (dn z.1,dn z.2))) :=
  d.comp Df.pr₂

namespace Prepare.Schedule
variable {c : Schedule M} {U : GenericFilter c.Cond} [hU : Fact (Gen M U)]
  {F : GenericFilter c.Low} [hF : Fact (Gen M F)]

def Projects (U : GenericFilter c.Cond) (F : GenericFilter c.Low) :=
  ∀ r, Gm F r ↔ Gm U (embed r)

namespace Projects

omit hU hF in
theorem image (h : Projects U F) {p : c.Cond} (e : Gm U p) : Gm F (cut p) :=
  (h _).mpr (e.up (below_cut p))

theorem quotient (h : Projects U F) {D : Ck M F c.Cond → Prop}
    (d : Df (Ext M F) D)
    (u : ∀ p : c.Cond, Gm F (cut p) → ∃ q, q ≤ p ∧ Gm F (cut q) ∧ D (up q)) :
    ∃ q, Gm U q ∧ D (up q) := by
  obtain ⟨R,_,e⟩ := exists_name d
  let T (s : c.Cond) := ∃ q r, s ≤ q ∧ cut s ≤ r ∧ R (q,r)
  by_contra n
  obtain ⟨p,hp,w⟩ := hU.out.avoid (D := T) (by unfold T; fun_prop) fun s hs ht => by
    obtain ⟨q,r,l,v,y⟩ := ht
    exact n ⟨q,hs.up l,(e q).mpr ⟨r,(h.image hs).up v,y⟩⟩
  obtain ⟨q,l,g,z⟩ := u p (h.image hp)
  obtain ⟨r,hr,v⟩ := (e q).mp z
  obtain ⟨a,_,j,k⟩ := g.dir hr
  obtain ⟨s,m,b⟩ := refine_cut q a j
  exact w s (m.trans l) ⟨q,r,m,b.trans_le k,v⟩

theorem pred (h : Projects U F) {D : Ck M F A → Prop} (d : Df (Ext M F) D) :
    Df (Ext M U) (fun z : Ck M U A => D (up (dn z))) := by
  obtain ⟨R,_,e⟩ := exists_name d
  exact (Df.gen (G := U) (S := fun a p => ∃ r, p = embed r ∧ R (a,r)) (by fun_prop)).congrP
    fun z => by
      rw [e]
      constructor
      · rintro ⟨r,hr,w⟩
        exact ⟨_,(h r).mp hr,r,rfl,w⟩
      · rintro ⟨_,hr,r,rfl,w⟩
        exact ⟨r,(h r).mpr hr,w⟩

theorem rel (h : Projects U F) {R : Ck M F A → Ck M F B → Prop}
    (d : Df (Ext M F) (fun z : Ck M F A × Ck M F B => R z.1 z.2)) :
    Df (Ext M U) (fun z : Ck M U A × Ck M U B => R (up (dn z.1)) (up (dn z.2))) :=
  (h.pred (Df.checked (R := R) d)).unchecked

theorem map (h : Projects U F) {f : Ck M F A → Ck M F B} (d : Df (Ext M F) f) :
    Df (Ext M U) (fun x : Ck M U A => (up (dn (f (up (dn x)))) : Ck M U B)) :=
  Df.of_graph ((h.rel (R := fun x y => y = f x) (by fun_prop)).congrP fun _ =>
    by simp only [Ck.ext_iff])

theorem emb (h : Projects U F) (e : Emb (Ext M F) (Ck M F A) (Ck M F B)) :
    Emb (Ext M U) (Ck M U A) (Ck M U B) := by
  obtain ⟨f,d,i⟩ := e
  refine ⟨_,h.map d,fun x y g => ?_⟩
  rw [Ck.ext_iff] at g
  have a : f (up (dn x)) = f (up (dn y)) := Ck.ext g
  have b := i a
  exact Ck.ext (congrArg (Ck.dn (M := M) (G := F)) b)

end Projects
end Prepare.Schedule
end
end Puente
