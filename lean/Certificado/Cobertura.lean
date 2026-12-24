import Certificado.Intervalos

/-! All internally countable sequences are covered, including those
outside any prescribed external list of standard sequences. -/
namespace Puente.Solovay
open Filter
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {k l : Ic M}

theorem coins {p : A → Prop} {q : B → Prop} {R : A → B → Prop}
    (d : Df M (fun z : A × B => R z.1 z.2)) (dp : Df M p) (dq : Df M q)
    (e : ∀ a, p a → ∃ b, q b ∧ R a b)
    (m : ∀ a a' b, R a b → R a' b → a = a') : num M p ≤ num M q := by
  have : Fact (Df M p) := ⟨dp⟩
  have : Fact (Df M q) := ⟨dq⟩
  rw [num_sub,num_sub,Ic.mk_le]
  obtain ⟨f,df,h⟩ := choice (M := M)
    (R := fun (x : {a // p a}) (y : {b // q b}) => R x.val y.val)
    (by fun_prop) fun x => by
      obtain ⟨b,hb,h⟩ := e _ x.property
      exact ⟨⟨b,hb⟩,h⟩
  exact ⟨f,df,fun x y g => Subtype.ext (m _ _ _ (h x) (by rw [g]; exact h y))⟩

theorem seq_small (a : k.Inacc) {p : A → Prop} (d : Df M p) (l : num M p < k) :
    num M (fun f : Fn M (Om M) A => ∀ n, p (f n)) < k := by
  let Q (f : Fn M (Om M) A) := ∀ n, p (f n)
  have : Fact (Df M Q) := ⟨by unfold Q; fun_prop⟩
  have : Fact (Df M p) := ⟨d⟩
  let g (f : {f // Q f}) (n : Om M) : {x // p x} := ⟨f.val n,f.property n⟩
  have dg : Df M (fun z : {f // Q f} × Om M => g z.1 z.2) := by unfold g; fun_prop
  change num M Q < k
  rw [num_sub]
  rw [num_sub] at l
  exact lt_of_le_of_lt (Ic.mk_le.mpr ⟨fun f => ⟨g f,dg.sec f⟩,Df.lam dg _,
    fun x y e => Subtype.ext (Fn.ext' fun i => congrArg
      (fun z : Fn M (Om M) {x // p x} => (z i).val) e)⟩)
    (a.fn ((Ic.mk_el _).trans_lt a.uncountable) l)

theorem seq_le {D : Filter (Parts l)} (u : Measure k l D) (reg : l.Regular)
    (a : k.Inacc) (le : k ≤ l) : Ic.mk M (Fn M (Om M) l.V) ≤ l := by
  let := u.ne
  obtain ⟨s,f,g,z,r⟩ := intervals u reg a.uncountable le
  obtain ⟨t,dt,_,j⟩ := reg.spaced g.df
  let P (i y : l.V) := t i ≤ y ∧ y ≤ g (t i)
  let Q (b i : l.V) := ∃ y, f b y ∧ P i y
  have dp : Df M (fun z : l.V × l.V => P z.1 z.2) := by unfold P; fun_prop
  have dq : Df M (fun z : l.V × l.V => Q z.1 z.2) := by unfold Q; fun_prop
  have small (b) : num M (Q b) < k := by
    refine (coins dp (dq.sec b) (f b).df (fun _ m => m) ?_).trans_lt (z b)
    intro x y w h i
    exact le_antisymm (le_of_not_gt fun l => (j _ _ l).not_ge (h.1.trans i.2))
      (le_of_not_gt fun l => (j _ _ l).not_ge (i.1.trans h.2))
  rw [← num_all]
  refine num_cover reg.inf (p := fun _ : l.V => True) (by fun_prop) (by fun_prop)
    (R := fun b (v : Fn M (Om M) l.V) => ∀ n, Q b (v n)) (by fun_prop)
    (num_all.trans (Ic.mk_V _)).le
    (fun b _ => (seq_small a (dq.sec b) (small b)).le.trans le) ?_
  intro v _
  obtain ⟨x,hx⟩ := (u.meet ((Ic.mk_el _).trans_lt a.uncountable)
    (fun n x => Q (s x) (v n)) (by fun_prop) (fun n => r (t (v n)))).exists
  exact ⟨s x,trivial,hx⟩

end
end Puente.Solovay
