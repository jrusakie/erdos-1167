import Certificado.Copia

/-!
Mixing lemma. A direct strengthening of the tail can realize the
separative effect of an arbitrary extension on its initial projection.
-/
namespace Puente.Prepare.Schedule
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {p q r a x u : M} {i j : c.J}

theorem union_low (h : p ε c.L i) (e : q ε c.L i) (g : c.Valid (un p q)) :
    un p q ε c.L i := by
  have b := g.below i
  rwa [pre_un,low_eq h,low_eq e] at b

namespace Mask
variable (h : Mask i r q) (hr : c.Valid r)
include h hr

theorem augment (e : a ε c.L j) (l : incl (pre q j.val) a) (m : incl (take r i.val) a) :
    un a (pre r j.val) ε c.L j :=
  union_low e (hr.below j)
    ((h.prefix_sim l m).union (low_valid e) (low_valid (hr.below j)))

theorem safe (hp : c.Valid p) (e : incl p r) (j : c.J) :
    Coherent (c.L j) (c.W j) (pre (un p q) j.val) (row (un p q) j.val) := by
  intro a ha l
  have pa := (pre_mono (incl.left _ _) _).trans l
  have qa := (pre_mono (incl.right _ _) _).trans l
  rw [row_un]
  by_cases m : incl (take r i.val) a
  · have f := h.augment hr ha qa m
    have oldTerm (t : M) (ht : t ε un (row p j.val) (row q j.val)) :
        ∃ v, v ε row r j.val ∧ ∀ x, x ε c.W j → ∀ b,
          fires (c.L j) t a x b → fires (c.L j) v (un a (pre r j.val)) x b := by
      rcases mem_un.mp ht with g|g
      · exact ⟨_,row_mono e _ _ g,fun _ _ _ a => a.mono (incl.left _ _)⟩
      obtain ⟨_,w,hw,rfl⟩ := h.at_row.mp g
      exact ⟨_,hw,fun _ hx _ g => ((guard_iff ha hx).mp g).2.mono (incl.left _ _)⟩
    intro t ht v hv x hx y hy d b h₁ h₂
    obtain ⟨w,hw,hg⟩ := oldTerm t ht
    obtain ⟨z,hz,hs⟩ := oldTerm v hv
    have check := hr.check j _ f (incl.right _ _)
    constructor
    · rintro rfl
      exact (check _ hw _ hw _ hx _ hy _ _ (hg _ hx _ h₁) (hg _ hy _ h₂)).1 rfl
    · exact (check _ hw _ hz _ hx _ hy _ _ (hg _ hx _ h₁) (hs _ hy _ h₂)).2
  · have oldTerm (t : M) (ht : t ε un (row p j.val) (row q j.val))
        (x : M) (hx : x ε c.W j) (b : Prop) (f : fires (c.L j) t a x b) : t ε row p j.val := by
      rcases mem_un.mp ht with g|g
      · exact g
      obtain ⟨_,w,hw,rfl⟩ := h.at_row.mp g
      exact (m ((guard_iff ha hx).mp f).1).elim
    intro t ht v hv x hx y hy d b h₁ h₂
    exact hp.check j _ ha pa _ (oldTerm t ht _ hx d h₁) _ (oldTerm v hv _ hy b h₂)
      _ hx _ hy _ _ h₁ h₂

theorem mix (hp : Above i p) (e : incl p r) : Above i (un p q) := by
  refine ⟨⟨?_,fun j _ => ?_⟩,?_⟩
  · intro x hx
    rcases mem_un.mp hx with g|g
    · exact hp.1.1 _ g
    obtain ⟨j,_,t,_,rfl⟩ := (h.mem x).mp g
    exact ⟨j,trivial,_,rfl⟩
  · refine ⟨?_,?_,?_,h.safe hr hp.1 e j⟩
    · rw [pre_un]
      exact (c.inacc j).un_lt (hp.1.span j) ((h.span j).trans_lt (hr.span j))
    · rw [row_un]
      apply incl.join (hp.1.pass j).2.1
      intro x hx
      obtain ⟨_,_,m,rfl⟩ := h.at_row.mp hx
      exact guard_pool ((hr.pass j).2.1 _ m)
    · rw [row_un,Ic.card_set]
      exact (c.inacc j).un_lt (hp.1.width j) ((h.width j).trans_lt (hr.width j))
  · rw [take,pre_un,← take,← take,hp.2,h.past,un_empty]

end Mask

theorem Above.blend (hp : Above i p) (hr : c.Valid r) (e : incl p r) :
    ∃ b, Above i b ∧ incl p b ∧ c.Mimics (un b (take r i.val)) r := by
  obtain ⟨q,h⟩ := hr.mask i
  exact ⟨_,h.mix hr hp e,incl.left _ _,h.dominates
    ((incl.right _ _).trans (incl.left _ _)) (incl.right _ _)⟩

end
end Puente.Prepare.Schedule
