import Certificado.SoporteCohen

/-! A decision diagram uses only κ indices. The local modulus is
chosen after a particular evaluation has taken place. -/
namespace Puente.Cohen
open OAI.PartitionConsistency.ForcingQuotient Tables
noncomputable section
variable {M X A : Type} [SetModel M] [Cod M X] [Small M X] [Cod M A] [Small M A]
  {k : Ic M}

abbrev MarksData (k : Ic M) := Fn M (k.V × Prop) Prop

def Supported (d : k.V) (u : MarksData k) := ∀ j b, u (j,b) → j < d
def BoundedMarks (u : MarksData k) := ∃ d, Supported d u

instance : Fact (Df M (BoundedMarks (k := k))) := by
  constructor; unfold BoundedMarks Supported; fun_prop

abbrev Marks (k : Ic M) := {u : MarksData k // BoundedMarks u}
abbrev Diagram (k : Ic M) := Fn M (k.V × k.V × k.V × Marks k) Prop

theorem marks_size (a : k.Inacc) : Ic.mk M (Marks k) ≤ k := by
  rw [← num_sub]
  have d : Df M (fun z : k.V × MarksData k => Supported z.1 z.2) := by
    unfold Supported; fun_prop
  refine num_cover a.inf (p := fun _ => True) (by fun_prop) (Fact.out : Df M (BoundedMarks (k := k))) d
    ((num_all.trans (Ic.mk_V _)).le) ?_ (fun _ ⟨i,h⟩ => ⟨i,trivial,h⟩)
  intro i _
  let f (u : MarksData k) : Fn M (Below i × Prop) Prop :=
    ⟨fun z => u (z.1.val,z.2),by fun_prop⟩
  have p := Prepare.props.trans_lt a.uncountable
  refine (bound_num (d.sec i) (f := f) (by unfold f; fun_prop) ?_).trans
    (a.fn (a.prod (Ic.below_lt i) p) p).le
  intro u m v n e
  apply Fn.ext'
  rintro ⟨j,b⟩
  by_cases h : j < i
  · exact congrArg (fun t : Fn M (Below i × Prop) Prop => t (⟨j,h⟩,b)) e
  exact propext ⟨fun l => (h (m _ _ l)).elim,fun l => (h (n _ _ l)).elim⟩

theorem diagram_size (a : k.Inacc) : Ic.mk M (Diagram k) ≤ k.exp := by
  have i := a.inf
  have v := (Ic.mk_V k).le
  exact Ic.fn_le i (Ic.pair_le i v (Ic.pair_le i v (Ic.pair_le i v (marks_size a))))
    ((Prepare.props.trans i).trans (Ic.lt_exp _).le)

def Describes (p : Cohen k X) (x : Fn M k.V X) (d : k.V) (u : Marks k) :=
  ∀ y b, assigns p y b → ∃ j, j < d ∧ x j = y ∧ u.val (j,b)

def diagram (t : Tests k X A) (b : A) (x : Fn M k.V X) : Diagram k :=
  ⟨fun z => ∃ p, t ((b,z.1),z.2.1,p) ∧ Describes p x z.2.2.1 z.2.2.2,
    by unfold Describes; fun_prop⟩

@[fun_prop] theorem df_diagram {B : Type} [Cod M B] {b : B → A} {x : B → Fn M k.V X}
    (t : Tests k X A) (u : Df M b) (v : Df M x) :
    Df M (fun z => diagram t (b z) (x z)) := by unfold diagram Describes; fun_prop

theorem describe (a : k.Inacc) (p : Cohen k X) (x : Fn M k.V X) (m : On p x) :
    ∃ d u, Describes p x d u ∧ ∀ j b, u.val (j,b) → assigns p (x j) b := by
  have := k.V_pos a.inf
  obtain ⟨f,w,e⟩ := choose_part (M := M) (p := active p) (R := fun y j => x j = y)
    (by fun_prop) (by fun_prop) m
  obtain ⟨d,r⟩ := Ic.cf_bdd_on (by fun_prop : Df M (active p))
    ((small p).trans_eq a.eq.symm) w
  refine ⟨d,⟨⟨fun z => z.1 < d ∧ assigns p (x z.1) z.2,by fun_prop⟩,
    d,fun _ _ h => h.1⟩,?_,fun _ _ h => h.2⟩
  intro y b h
  have l : active p y := ⟨b,h⟩
  exact ⟨f y,r _ l,e _ l,r _ l,show assigns p (x (f y)) b by rw [e _ l]; exact h⟩

theorem continuous {G : GenericFilter (Cohen k X)} [g : Fact (Gen M G)]
    (a : k.Inacc) (T : Table M (Cohen k X) (A × k.V) k.V)
    (E : Fn M A (Fn M k.V X)) (v : ∀ b, Detects T.data b (E b))
    (b : A) (i : k.V) :
    ∃ d s, ∀ b', diagram T.data b (E b) = diagram T.data b' (E b') →
      (∀ j, j < d → bit G (E b j) = bit G (E b' j)) → T.Hit G (b',i) s := by
  obtain ⟨p,s,hp,h,onp⟩ := local_hit (G := G) a T (v b) i
  obtain ⟨d,u,l,r⟩ := describe a p (E b) onp
  refine ⟨d,s,?_⟩
  intro c e m
  have z : diagram T.data b (E b) (i,s,d,u) := ⟨p,h,l⟩
  rw [e] at z
  obtain ⟨q,hq,w⟩ := z
  refine ⟨q,belongs a ?_,hq⟩
  intro y t ht
  obtain ⟨j,jd,rfl,hu⟩ := w y t ht
  exact (m j jd).symm.trans (value hp (r j t hu))

end
end Puente.Cohen
