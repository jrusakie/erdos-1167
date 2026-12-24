import Certificado.Accion

/-! Averaging names. A ticket must be dense below the corresponding
master action, not merely compatible with it. -/
namespace Puente.Action
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P Z B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M P] [Small M P]
  [Preorder P] [DfOrder M P] [Cod M Z] [Small M Z] [Cod M B]
  {D : Filter A} {z : A → Z} {k : Ic M} (a : Action M D z P)

omit [Small M A] [Small M Z] in
@[fun_prop] theorem go_df {f : B → A} {g : B → P} (df : Df M f) (dg : Df M g) :
    Df M (fun x => a.go (f x) (g x)) := a.df.comp (df.pair dg)

abbrev Name (M Z P : Type) [SetModel M] [Cod M Z] [Cod M P] := Fn M (Z × P) Prop

def Down (R : Name M Z P) := ∀ y p q, q ≤ p → R (y,p) → R (y,q)
def Strong (R : Name M Z P) (p : P) :=
  ∀ᶠ s in D, ∀ q, q ≤ a.go s p → ∃ r, r ≤ q ∧ R (z s,r)

@[fun_prop] theorem down_df {f : B → Name M Z P} (df : Df M f) :
    Df M (fun x => Down (f x)) := by unfold Down; fun_prop

theorem strong_df (u : Ultra k D) (dz : Df M z) :
    Df M (fun x : Name M Z P × P => a.Strong x.1 x.2) := by
  unfold Strong
  apply u.eventually
  fun_prop

variable {a} {p q : P} {R T : Name M Z P}

omit [Small M A] [Small M Z] in
theorem Strong.mono (h : a.Strong R p) (e : q ≤ p) : a.Strong R q := by
  unfold Strong at *
  filter_upwards [h,a.mono p q e] with s l m r g
  exact l r (g.trans m)

omit [Small M A] in
theorem Strong.inter (h : a.Strong R p) (t : a.Strong T p) (d : Down R) :
    a.Strong (⟨fun x => R x ∧ T x,by fun_prop⟩ : Name M Z P) p := by
  unfold Strong at *
  filter_upwards [h,t] with s l m q g
  obtain ⟨r,e,h'⟩ := l _ g
  obtain ⟨v,j,k⟩ := m r (e.trans g)
  exact ⟨v,j.trans e,d _ _ _ j h',k⟩

variable (a) (G : GenericFilter P)

def Wins (X : Ck M G Z → Prop) : Prop :=
  ∃ R : Name M Z P, Down R ∧ (∃ p, Gm G p ∧ a.Strong R p) ∧
    ∀ x : Ck M G Z, (∃ p, Gm G p ∧ R (dn x,p)) → X x

def derived : Filter (Ck M G Z) where
  sets := {s | a.Wins G (fun x => x ∈ s)}
  univ_sets := by
    obtain ⟨p,hp⟩ := Gm.ne G
    exact ⟨⟨fun _ => True,by fun_prop⟩,fun _ _ _ _ _ => trivial,
      ⟨p,hp,Eventually.of_forall fun _ q _ => ⟨q,le_rfl,trivial⟩⟩,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro X Y ⟨R,d,g,e⟩ h
    exact ⟨R,d,g,fun x a => h (e x a)⟩
  inter_sets := by
    rintro X Y ⟨R,d,⟨p,hp,f⟩,e⟩ ⟨T,g,⟨q,hq,j⟩,l⟩
    obtain ⟨r,hr,u,v⟩ := hp.dir hq
    refine ⟨⟨fun x => R x ∧ T x,by fun_prop⟩,fun y p q z h =>
      ⟨d y p q z h.1,g y p q z h.2⟩,⟨r,hr,(f.mono u).inter (j.mono v) d⟩,?_⟩
    rintro x ⟨q,hq,w⟩
    exact ⟨e x ⟨q,hq,w.1⟩,l x ⟨q,hq,w.2⟩⟩

theorem derived_iff {X : Ck M G Z → Prop} :
    (∀ᶠ x in a.derived G, X x) ↔ a.Wins G X := Iff.rfl

theorem old {V : Z → Prop} (d : Df M V) (e : ∀ᶠ s in D, V (z s)) :
    ∀ᶠ x in a.derived G, V (dn x) := by
  obtain ⟨p,hp⟩ := Gm.ne G
  refine ⟨⟨fun x => V x.1,by fun_prop⟩,fun _ _ _ _ h => h,⟨p,hp,?_⟩,?_⟩
  · exact e.mono fun _ h q _ => ⟨q,le_rfl,h⟩
  · exact fun _ h => h.choose_spec.2

variable [hG : Fact (Gen M G)]

theorem proper [D.NeBot] : (a.derived G).NeBot := by
  apply Filter.forall_mem_nonempty_iff_neBot.mp
  rintro X ⟨R,down,⟨p,hp,g⟩,w⟩
  have d : Df M (fun q : P => ∃ x, R (x,q)) := by fun_prop
  obtain ⟨q,hq,_,y,e⟩ := hG.out.below hp d (fun q l => by
    obtain ⟨s,m,j⟩ := (show (∀ᶠ s in D, ∀ r, r ≤ a.go s q → ∃ v, v ≤ r ∧ R (z s,v))
      from g.mono l).and (a.master q) |>.exists
    obtain ⟨r,u,h⟩ := m _ le_rfl
    obtain ⟨v,i,n⟩ := j r u
    exact ⟨v,n,z s,down _ _ _ i h⟩)
  exact ⟨up y,w _ ⟨_,hq,e⟩⟩

theorem definable (u : Ultra k D) (dz : Df M z) :
    Df (Ext M G) (fun X : Fn (Ext M G) (Ck M G Z) Prop => ∀ᶠ x in a.derived G, X x) := by
  have d := Df.pred (G := G) (S := fun R : Name M Z P => Down R) (by fun_prop)
  have f := Df.gen (G := G) (S := a.Strong) (a.strong_df u dz)
  have j := Df.gen₂ (G := G) (S := fun (R : Name M Z P) (x : Z) p => R (x,p)) (by fun_prop)
  let N := Ck M G (Name M Z P)
  have e : Df (Ext M G) (fun X : Fn (Ext M G) (Ck M G Z) Prop =>
      ∃ R : N, Down (dn R) ∧ (∃ p, Gm G p ∧ a.Strong (dn R) p) ∧
        ∀ x, (∃ p, Gm G p ∧ (dn R) (dn x,p)) → X x) := by
    refine Df.ex (Df.and (d.comp Df.snd') (Df.and (f.comp Df.snd') (Df.all (Df.imp ?_ ?_))))
    · exact j.comp ((Df.snd Df.fst').pair Df.snd')
    · exact (Df.fst Df.fst').app Df.snd'
  refine e.congrP fun X => ⟨?_,?_⟩
  · rintro ⟨R,h⟩
    exact ⟨up R,h⟩
  · rintro ⟨R,h⟩
    exact ⟨dn R,h⟩

end
end Puente.Action
