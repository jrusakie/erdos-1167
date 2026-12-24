import Certificado.Guia

/-! Removing one point from a decision, the key Prikry argument. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S : Type} [SetModel M] [Cod M S] [Small M S]
  {k χ : Ic M} {c : Sequence k χ} {e a b : Point k} {i : χ.V}
  {t : Code k S} {w : Raw k}

theorem Name.contract (h : c.Name e t) (r : c.Active e i) (sm : Ic.mk M S < width e)
    (l : a < e) (u : c.Adm a w)
    (v : Likes (c.U e i) (fun b => ∃ s, c.Advance e t a w b s)) :
    ∃ s, c.Decides e t a w s := by
  obtain ⟨A,m,g⟩ := h.uniform
  obtain ⟨s,L,H,z,f⟩ := projected r sm v
  let B : Sub k := ⟨fun y => A y ∧ c.guide i L H y,by fun_prop⟩
  have d : c.Big e B :=
    m.inter (big_guide r z fun _ j => ⟨(f _ j).2.1,(f _ j).2.2.2.1⟩)
  refine ⟨s,B,d,h.close _ (u.stem l d) s ?_⟩
  intro p hp le
  obtain ⟨ha,low,top⟩ := from_stem u le
  obtain ⟨q,b,hq,qle,hb,j,ab,prior⟩ := hp.first ha r z
    (L := L) fun x l g => (top x l g).1.2
  obtain ⟨be,bi,_,bl,dc⟩ := f b j
  have sc := u.stem ab bl
  refine ⟨q,hq,qle,h.mono _ (sc.stem be m) _ hq ?_ _ (g b be _ sc s dc)⟩
  refine to_stem hb (to_stem ⟨qle.1 _ ha,ab⟩ ?_ ?_) ?_
  · rw [cut_cut ab]
    exact (cut_mono _ qle).trans low
  · intro x hx ax
    have xi := hq.below_stem hb hx.1 hx.2 (fun y hy xy yb =>
      (prior _ hy (ax.trans_le xy) yb).trans_eq bi.symm)
    exact ⟨hx.2,(top x (qle.2 _ hx.1) ax).1.2.1 (xi.trans_eq bi),Or.inr xi⟩
  intro x hx bx
  have y := top x (qle.2 _ hx) (ab.trans bx)
  exact ⟨hq.lt _ hx,y.1.1,y.2⟩

theorem Name.barrier (h : c.Name e t) (sm : (∃ i, c.Active e i) → Ic.mk M S < width e) :
    ∃ B : Sub k, c.Big e B ∧ ∀ b, B b → ∀ a, a < b → ∀ w, c.Adm a w →
      (∃ s, c.Advance e t a w b s) → ∃ s, c.Decides e t a w s := by
  let R (a : Point k) (w : Raw k) (b : Point k) :=
    (∃ s, c.Advance e t a w b s) → ∃ s, c.Decides e t a w s
  have g (a) (l : a < e) (w) (m : c.Adm a w) : c.Big e (R a w) := by
    intro i r
    have d : Df M (R a w) := by unfold R; fun_prop
    rcases r.n.ultra.split (fun b => ∃ s, c.Advance e t a w b s) (by fun_prop) with v|v
    · have u := h.contract r (sm ⟨i,r⟩) l m ((r.n.valid.eventually (by fun_prop)).mp v)
      exact r.n.valid.mono r.n.valid.full d (fun _ _ _ => u)
    exact r.n.valid.mono ((r.n.valid.eventually (by fun_prop)).mp v) d (fun _ n q => (n q).elim)
  let B : Sub k := ⟨fun b => ∀ a, a < b → ∀ w, c.Adm a w → R a w b,by unfold R; fun_prop⟩
  exact ⟨B,c.diag_big (P := fun a b => ∀ w, c.Adm a w → R a w b) (by unfold R; fun_prop)
    (fun a l => big_shrink (by fun_prop) (fun ⟨_,u⟩ => u.card l)
      (B := R a) (by unfold R; fun_prop) (g a l)),fun _ f => f⟩

end
end Puente.Mag.Sequence
