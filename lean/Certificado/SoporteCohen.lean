import Certificado.BitsCohen

/-! At most κ coordinates suffice for deciding one row of κ values.
Maximal antichains and their simultaneous choice live in the ground model. -/
namespace Puente.Cohen
open OAI.PartitionConsistency.ForcingQuotient Tables
noncomputable section
variable {M X A : Type} [SetModel M] [Cod M X] [Small M X] [Cod M A] [Small M A]
  {k : Ic M}

def On (p : Cohen k X) (x : k.V → X) := ∀ y, active p y → ∃ j, x j = y

@[fun_prop] theorem df_on {B : Type} [Cod M B] {p : B → Cohen k X}
    {x : B → k.V → X} (d : Df M p) (e : Df M (fun z : B × k.V => x z.1 z.2)) :
    Df M (fun a => On (p a) (x a)) := by unfold On; fun_prop

theorem support [Nonempty X] (a : k.Inacc) {D : k.V → Cohen k X → Prop}
    (d : Df M (fun z : k.V × Cohen k X => D z.1 z.2)) :
    ∃ x : Fn M k.V X, ∀ i p, D i p → ∃ q, D i q ∧ Compatible p q ∧ On q x := by
  obtain ⟨B,dB,h⟩ := choice (M := M) (R := fun i b => Front (D i) b)
    (by unfold Front Anti; fun_prop) (fun i => front (d.sec i))
  let R (i : k.V) (y : X) := ∃ p, B i p ∧ active p y
  have dr : Df M (fun z : k.V × X => R z.1 z.2) := by unfold R; fun_prop
  have r (i) : num M (R i) ≤ k :=
    num_cover a.inf (B i).df (dr.sec i) (R := active) (by fun_prop)
      (cc a (B i).df (h i).1) (fun p _ => (small p).le) (fun _ m => m)
  let U (y : X) := ∃ i, R i y
  have du : Df M U := by unfold U; fun_prop
  have m := num_cover a.inf (p := fun _ => True) (by fun_prop) du dr
    (num_all.trans (Ic.mk_V _)).le (fun i _ => r i) (fun _ ⟨i,u⟩ => ⟨i,trivial,u⟩)
  obtain ⟨f,g⟩ := num_bound_V du a.inf m
  obtain ⟨x,dx,v⟩ := choice (M := M) (R := fun i y => ∀ z, U z → f z = i → y = z)
    (by fun_prop) (by
      intro i
      by_cases e : ∃ z, U z ∧ f z = i
      · obtain ⟨z,t,rfl⟩ := e
        exact ⟨z,fun y u h => g _ t _ u h.symm⟩
      exact ⟨Classical.arbitrary X,fun z t r => (e ⟨z,t,r⟩).elim⟩)
  refine ⟨⟨x,dx⟩,?_⟩
  intro i p s
  obtain ⟨q,hq,l⟩ := (h i).2.2 _ s
  exact ⟨q,(h i).2.1 _ hq,l,fun y u => ⟨f y,v _ y ⟨i,q,hq,u⟩ rfl⟩⟩

abbrev Tests (k : Ic M) (X A : Type) [Cod M X] [Small M X] [Cod M A] :=
  Fn M ((A × k.V) × k.V × Cohen k X) Prop

def Detects (t : Tests k X A) (b : A) (x : Fn M k.V X) :=
  ∀ i p, (∃ j, t ((b,i),j,p)) → ∃ q, (∃ j, t ((b,i),j,q)) ∧ Compatible p q ∧ On q x

theorem supports [Nonempty X] (a : k.Inacc) (t : Tests k X A) :
    ∃ E : Fn M A (Fn M k.V X), ∀ b, Detects t b (E b) := by
  obtain ⟨E,d,h⟩ := choice (M := M) (R := Detects t) (by unfold Detects; fun_prop)
    (fun b => support a (D := fun i p => ∃ j, t ((b,i),j,p)) (by fun_prop))
  exact ⟨⟨E,d⟩,h⟩

omit [Small M A] in
theorem local_hit {G : GenericFilter (Cohen k X)} [g : Fact (Gen M G)]
    (a : k.Inacc) (T : Table M (Cohen k X) (A × k.V) k.V) {b : A} {x : Fn M k.V X}
    (v : Detects T.data b x) (i : k.V) :
    ∃ p j, Gm G p ∧ (T.row (b,i)).forces p j ∧ On p x := by
  let R (p : Cohen k X) := ∃ q, p ≤ q ∧ On q x ∧ ∃ j, T.data ((b,i),j,q)
  have ex (p) : ∃ r, r ≤ p ∧ R r := by
    obtain ⟨u,d,j,h⟩ := (T.row (b,i)).dense p
    obtain ⟨q,z,w,e⟩ := v i u ⟨j,h⟩
    obtain ⟨r,l,m⟩ := w.extend a.uncountable
    exact ⟨r,l.trans d,q,m,e,z⟩
  have df : Df M R := by
    have d := T.df.comp (f := fun z : (Cohen k X × Cohen k X) × k.V =>
      ((b,i),z.2,z.1.2)) (by fun_prop)
    exact Df.ex (Df.and (by fun_prop) (Df.and (by fun_prop) (Df.ex d)))
  obtain ⟨_,u,p,l,e,j,h⟩ := g.out.meet R df ex
  exact ⟨p,j,u.up l,h,e⟩

end
end Puente.Cohen
