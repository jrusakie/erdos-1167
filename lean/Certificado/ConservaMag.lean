import Certificado.Repeticion

/-! No collapsing λ, witnessed by the impossibility of an injection.
All extension maps on the prescribed small domains are old. -/
open OAI.PartitionConsistency.ForcingQuotient Erdos1167
namespace Puente.Mag.Sequence
open Tables
noncomputable section
variable {M S I : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  {k χ : Ic M} {c : Sequence k χ} {e : Point k}

theorem hit_val {G : GenericFilter (c.Cond e)}
    {T : Table M (c.Cond e) I S} {i : I} {s z : S} {p : c.Cond e}
    (h : Gm G p) (v : tableCode T i (p.val,s)) (g : T.Hit G i z) : z = s := by
  obtain ⟨q,hq,w⟩ := g
  obtain ⟨r,_,l,m⟩ := h.dir hq
  exact ((read T i p.property _).mp v) r l _ ((T.row i).mono m w)

variable [Countable M] (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem no_fold : NoFold G k := by
  intro S _ _ sm
  apply Ic.mk_lt.mpr
  rintro ⟨F,dF,j⟩
  obtain ⟨_,_,T,_,_,_,z⟩ := onto (G := G) (X := k.V) (S := S) ⟨F,dF⟩
  let t : Fn M k.V (Code k S) := ⟨tableCode T,df_tableCode T⟩
  obtain ⟨p,hp,x,y,n,s,w,u⟩ := g.out.meet
    (fun p => ∃ x y, x ≠ y ∧ ∃ s, t x (p.val,s) ∧ t y (p.val,s)) (by fun_prop) (by
      intro q
      obtain ⟨p,hp,l,r⟩ := repeated t (table_name T) sm q.property
      exact ⟨⟨p,hp⟩,l,r⟩)
  have f := hit_val hp (T := T) w ((z _ _).mpr rfl)
  have r := hit_val hp (T := T) u ((z _ _).mpr rfl)
  exact n (congrArg dn (j (Ck.ext (f.trans r.symm))))

theorem no_fold_small (le : Ic.mk M I ≤ χ.exp) (m : Ic.mk M S < Ic.mk M I) :
    Ic.mk (Ext M G) (Ck M G S) < Ic.mk (Ext M G) (Ck M G I) := by
  apply Ic.mk_lt.mpr
  rintro ⟨F,dF,j⟩
  have v := old (G := G) le (m.le.trans le) ⟨F,dF⟩
  exact Ic.mk_lt.mp m ⟨_,v,fun _ _ e => congrArg dn (j (Ck.ext e))⟩

theorem old_pred (le : Ic.mk M I ≤ χ.exp) {p : Ck M G I → Prop}
    (d : Df (Ext M G) p) : Df M (fun x => p (up x)) := by
  classical
  let F (i : Ck M G I) : Ck M G Prop := if p i then up True else up False
  have df : Df (Ext M G) F := by unfold F; fun_prop
  have sm : Ic.mk M Prop ≤ χ.exp :=
    (Ic.mk_le.mpr (Sq.of_inf (χ.V_infinite c.high.le)).prop_le).trans
      ((Ic.mk_V _).trans_le (Ic.lt_exp _).le)
  have h := old (G := G) le sm ⟨F,df⟩
  exact h.congrP (fun x => by change p (up x) ↔ dn (F (up x)); simp [F,apply_ite dn])

end
end Puente.Mag.Sequence
