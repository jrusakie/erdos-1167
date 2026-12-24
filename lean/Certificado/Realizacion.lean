import Certificado.Representacion

/-! Complete lifting of strengthenings and reflection of compatibility. -/
namespace Puente.Prepare.Schedule
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {F : GenericFilter c.Low}
  [hF : Fact (Gen M F)] {p q : c.Cond} {R : M} {u : Upper F} {e : NoFold F c.k}

omit hF in
theorem refine_iff : p ≤ q ↔ cut p ≤ cut q ∧ incl (row q.val c.k) (row p.val c.k) := by
  refine ⟨fun l => ⟨cut_mono l,row_mono l _⟩,fun ⟨l,m⟩ => ?_⟩
  change incl q.val p.val
  rw [q.property.last.split]
  apply incl.join
  · exact (show incl (pre q.val c.k) (pre p.val c.k) from l).trans (pre_sub _ _)
  · intro a ha
    obtain ⟨t,mt,rfl⟩ := mem_tag.mp ha
    exact mem_row.mp (m t mt)

theorem Safe.realize (h : Safe u R) {s : c.Low} (g : Gm F s) :
    ∃ p : c.Cond, Gm F (cut p) ∧ cut p ≤ s ∧ row p.val c.k = R := by
  obtain ⟨r,hr,l⟩ := h.localize
  obtain ⟨a,ha,w,v⟩ := g.dir hr
  have t := atop a.property ⟨h.pool,h.small.trans_eq (Ic.card_set c.k).symm,
    l.mono v (incl.refl _)⟩
  let p : c.Cond := ⟨_,t.1⟩
  have b : cut p = a := by
    apply Low.ext
    change pre (un a.val (tag c.last.val R)) c.last.val = a.val
    rw [pre_un,low_eq a.property,pre_tag _ le_rfl,un_empty]
  refine ⟨p,b.symm ▸ ha,b.trans_le w,?_⟩
  change row (un a.val (tag c.last.val R)) c.last.val = R
  rw [row_un,low_empty a.property le_rfl,row_tag,empty_un]

theorem complete_eval [Countable M] {g : Gm F (cut p)} (l : u ≤ eval e p g) :
    ∃ q, q ≤ p ∧ ∃ v : Gm F (cut q), eval e q v = u := by
  obtain ⟨S,h,w⟩ := represent u
  obtain ⟨q,v,m,s⟩ := ((Safe.of_le l).union h).realize g
  refine ⟨q,refine_iff.mpr ⟨m,by rw [s]; exact incl.left _ _⟩,v,le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨t,mt,r⟩ := w z hz
    exact ⟨t,by rw [s]; exact incl.right _ _ _ mt,r⟩
  · rintro z ⟨t,mt,r⟩
    exact ((Safe.of_le l).union h).agree t (s ▸ mt) _ r

theorem compatible_eval {g : Gm F (cut p)} {v : Gm F (cut q)}
    (l : u ≤ eval e p g) (m : u ≤ eval e q v) : ∃ t, t ≤ p ∧ t ≤ q := by
  obtain ⟨r,hr,a,b⟩ := g.dir v
  obtain ⟨t,_,j,w⟩ := ((Safe.of_le l).union (Safe.of_le m)).realize hr
  exact ⟨t,refine_iff.mpr ⟨j.trans a,by rw [w]; exact incl.left _ _⟩,
    refine_iff.mpr ⟨j.trans b,by rw [w]; exact incl.right _ _⟩⟩

end
end Puente.Prepare.Schedule
