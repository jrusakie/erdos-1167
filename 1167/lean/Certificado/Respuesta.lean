import Certificado.Actividad

/-! Every new subset is decided by the derived filter. For functions,
the same argument gives the value at the seed, which may vary with it. -/
namespace Puente.Action
open Filter OAI.PartitionConsistency.ForcingQuotient Tables
noncomputable section

variable {M A P Z B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M P] [Small M P]
  [Preorder P] [DfOrder M P] [Cod M Z] [Small M Z] [Cod M B] [Small M B]
  {D : Filter A} {z : A → Z} {k : Ic M} (a : Action M D z P)
  (G : GenericFilter P) [hG : Fact (Gen M G)]

theorem response (u : Ultra k D) (dz : Df M z)
    (R : Z → P → Prop) (dr : Df M (fun x : Z × P => R x.1 x.2))
    (dense : ∀ y p, ∃ q, q ≤ p ∧ R y q) :
    ∃ p, Gm G p ∧ ∀ᶠ s in D, ∃ r, R (z s) r ∧ Sim (a.go s p) r := by
  apply hG.out.meet _ _ (a.decide R dr dense)
  apply u.eventually
  fun_prop

theorem wins (R : Z → P → Prop) (dr : Df M (fun x : Z × P => R x.1 x.2))
    (down : ∀ y p q, q ≤ p → R y p → R y q)
    {p : P} (hp : Gm G p)
    (h : ∀ᶠ s in D, ∃ r, R (z s) r ∧ Sim (a.go s p) r)
    {X : Ck M G Z → Prop} (e : ∀ y q, Gm G q → R y q → X (up y)) :
    ∀ᶠ y in a.derived G, X y := by
  refine ⟨⟨_,dr⟩,down,⟨p,hp,?_⟩,?_⟩
  · refine h.mono ?_
    rintro s ⟨r,g,m⟩ q l
    obtain ⟨v,f,k⟩ := m _ l
    exact ⟨_,f,down _ _ _ k g⟩
  · rintro y ⟨q,g,l⟩
    exact e _ _ g l

theorem split (u : Ultra k D) (dz : Df M z) (X : Ck M G Z → Prop) (dx : Df (Ext M G) X) :
    (∀ᶠ x in a.derived G, X x) ∨ ∀ᶠ x in a.derived G, ¬X x := by
  obtain ⟨R,g,e⟩ := exists_name dx
  let N (y : Z) (p : P) := ∀ q, q ≤ p → ¬R (y,q)
  have dn' : Df M (fun x : Z × P => N x.1 x.2) := by unfold N; fun_prop
  obtain ⟨p,hp,m⟩ := a.response G u dz (fun y p => R (y,p) ∨ N y p)
    (by unfold N; fun_prop) (fun y p => by
      by_cases h : ∃ q, q ≤ p ∧ R (y,q)
      · obtain ⟨q,l,r⟩ := h
        exact ⟨q,l,.inl r⟩
      · exact ⟨p,le_rfl,.inr fun q l d => h ⟨q,l,d⟩⟩)
  have d : Df M (fun s => ∃ r, R (z s,r) ∧ Sim (a.go s p) r) := by fun_prop
  rcases u.split _ d with y|n
  · exact .inl (a.wins G (fun b p => R (b,p)) R.df (fun _ _ _ l => g l) hp y
      fun x q g r => (e x).mpr ⟨q,g,r⟩)
  · refine .inr (a.wins G N dn' (fun _ _ _ l g w m => g w (m.trans l)) hp ?_ ?_)
    · filter_upwards [m,n] with s h l
      obtain ⟨r,t,m'⟩ := h
      exact ⟨_,t.resolve_left (fun v => l ⟨r,v,m'⟩),m'⟩
    · intro b q hq n' x
      obtain ⟨w,hw,v⟩ := (e b).mp x
      obtain ⟨r,_,l,r'⟩ := hq.dir hw
      exact n' _ l (g r' v)

theorem table (u : Ultra k D) (dz : Df M z) (C : Table M P Z B) :
    ∃ p, Gm G p ∧ ∀ᶠ s in D, ∃ b r, (C.row (z s)).forces r b ∧ Sim (a.go s p) r := by
  have d : Df M (fun x : Z × P => ∃ b, (C.row x.1).forces x.2 b) :=
    Df.ex (C.df.comp (f := fun z : (Z × P) × B => (z.1.1,z.2,z.1.2)) (by fun_prop))
  obtain ⟨p,hp,g⟩ := a.response G u dz _ d (fun x => (C.row x).dense)
  refine ⟨p,hp,g.mono ?_⟩
  rintro s ⟨r,⟨b,e⟩,f⟩
  exact ⟨b,r,e,f⟩

theorem decides (C : Table M P Z B)
    {p : P} (hp : Gm G p) {Q : Z → B → Prop} (d : Df M (fun x : Z × B => Q x.1 x.2))
    (h : ∀ᶠ s in D, ∃ b, Q (z s) b ∧
      ∃ r, (C.row (z s)).forces r b ∧ Sim (a.go s p) r) :
    ∀ᶠ y in a.derived G, ∃ b, Q (dn y) b ∧ C.Hit G (dn y) b := by
  refine a.wins G (fun y r => ∃ b, Q y b ∧ (C.row y).forces r b) ?_ ?_ hp ?_ ?_
  · exact Df.ex (Df.and (d.comp (f := fun z : (Z × P) × B => (z.1.1,z.2)) (by fun_prop))
      (C.df.comp (f := fun z : (Z × P) × B => (z.1.1,z.2,z.1.2)) (by fun_prop)))
  · rintro y _ _ l ⟨b,hb,g⟩
    exact ⟨b,hb,(C.row y).mono l g⟩
  · refine h.mono ?_
    rintro s ⟨b,u,r,g,e⟩
    exact ⟨r,⟨b,u,g⟩,e⟩
  · rintro y r hr ⟨b,m,g⟩
    exact ⟨b,m,r,hr,g⟩

end
end Puente.Action
