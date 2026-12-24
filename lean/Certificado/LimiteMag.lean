import Certificado.Coincidencia

/-! No λ distinct new subsets on a bounded checked segment. -/
open OAI.PartitionConsistency.ForcingQuotient Erdos1167
namespace Puente.Mag.Sequence
open Tables
noncomputable section
variable {M S I : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  {k χ : Ic M} {c : Sequence k χ} (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem simultaneous (T : Table M c.Forcing (k.V × I) S)
    (si : Ic.mk M I < k) (ss : Ic.mk M S < k) :
    ∃ x y : k.V, x ≠ y ∧ ∀ i (s z : S), T.Hit G (x,i) s → T.Hit G (y,i) z → s = z := by
  let t : Fn M (k.V × I) (Code k S) := ⟨tableCode T,df_tableCode T⟩
  let D (p : c.Forcing) := ∃ x y, x ≠ y ∧ ∀ q : c.Forcing, q ≤ p → ∀ i, ∃ d : c.Forcing,
    d ≤ q ∧ ∃ s, t (x,i) (d.val,s) ∧ t (y,i) (d.val,s)
  have ex (p : c.Forcing) : ∃ q, q ≤ p ∧ D q := by
    have i := (χ.V_pos c.high.le).some
    obtain ⟨y,q,hq,l,m,_⟩ := p.property.add_at (Or.inl rfl) (c.active_cap i) (c.active_cap i).n.valid.full
    obtain ⟨a,ma,mx⟩ := Fnt.max q.1.df hq.fin ⟨y,m⟩
    obtain ⟨r,v,u,x,y,n,h⟩ := same_pattern t (table_name T) si ss hq ma mx
    refine ⟨⟨r,v⟩,u.trans l,x,y,n,?_⟩
    intro w f j
    obtain ⟨d,r,l,s⟩ := h _ w.property f j
    exact ⟨⟨d,r⟩,l,s⟩
  obtain ⟨p,hp,x,y,n,h⟩ := g.out.meet D (by unfold D; fun_prop) ex
  refine ⟨x,y,n,?_⟩
  intro i s z l r
  obtain ⟨q,hq,_,v,w,b⟩ := g.out.below hp (D := fun q =>
    ∃ v, t (x,i) (q.val,v) ∧ t (y,i) (q.val,v)) (by fun_prop) (fun u z => h u z i)
  exact (hit_val hq w l).trans (hit_val hq b r).symm

variable [Countable M]

theorem powers (si : Ic.mk M I < k) : (Ic.mk (Ext M G) (Ck M G I)).exp < target G k := by
  classical
  rw [Ic.exp_mk,target,Ic.mk_lt]
  rintro ⟨f,df,j⟩
  let X := k.V × I
  let R (x : Ck M G X) := f (up (dn x).1) (up (dn x).2)
  have dr : Df (Ext M G) R :=
    Df.app (df.comp (Df.lift (f := fun z : k.V × I => z.1) (by fun_prop)))
      (Df.lift (f := fun z : k.V × I => z.2) (by fun_prop))
  let F : New M G X Prop := ⟨fun x => if R x then up True else up False,by fun_prop⟩
  obtain ⟨_,_,T,_,_,_,z⟩ := onto F
  have sm : Ic.mk M Prop < k :=
    (Ic.mk_le.mpr (Sq.of_inf (χ.V_infinite c.high.le)).prop_le).trans_lt
      ((Ic.mk_V _).trans_lt ((Ic.lt_exp _).trans c.small))
  obtain ⟨x,y,n,v⟩ := simultaneous G T si sm
  refine n (congrArg dn (j (Fn.ext' ?_)))
  rintro ⟨i⟩
  have eq := v i _ _ ((z _ _).mpr rfl) ((z _ _).mpr rfl)
  simpa [F,R,apply_ite dn] using eq

theorem limit (i : Ic (Ext M G)) (l : i < target G k) : i.exp < target G k := by
  obtain ⟨b,h⟩ := cover_any c.a.inf ((Ic.mk_V _).trans_lt l)
  exact (Ic.exp_mono ((Ic.mk_V i).ge.trans (Ic.mk_le.mpr h))).trans_lt
    (powers G (Ic.below_lt b))

end
end Puente.Mag.Sequence
