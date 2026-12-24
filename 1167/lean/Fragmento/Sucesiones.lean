import Fragmento.Cotas

/-!
Amplify one measure to every family of short functions. For a varying
small part s of X, take the functions with image in s. Normality is
proved by pressing down each output coordinate, then intersecting the
resulting large sets internally. No appeal to an ultrapower is needed.
-/
namespace Puente.Bounded
open Filter
noncomputable section
variable {M A X I : Type} [SetModel M] [Cod M A] [Small M A] [Cod M X] [Small M X]
  [Cod M I] [Small M I] {k : Ic M} {D : Filter A} {s : A → X → Prop}

theorem functions_small (a : k.Inacc) (l : Ic.mk M I < k) {p : X → Prop} (d : Df M p)
    (n : num M p < k) : num M (fun f : Fn M I X => ∀ i, p (f i)) < k := by
  let q (f : Fn M I X) := ∀ i, p (f i)
  have dp : Fact (Df M p) := ⟨d⟩
  have dq : Fact (Df M q) := ⟨by unfold q; fun_prop⟩
  change num M q < k
  rw [num_sub]
  rw [num_sub] at n
  let F (z : {f : Fn M I X // q f}) (i : I) := (⟨z.val i,z.property i⟩ : {x : X // p x})
  have df : Df M (fun y : {f : Fn M I X // q f} × I => F y.1 y.2) := by
    unfold F; fun_prop
  let g (z : {f : Fn M I X // q f}) : Fn M I {x : X // p x} := ⟨F z,df.sec z⟩
  have dg : Df M g := Df.lam df _
  apply lt_of_le_of_lt _ (a.fn l n)
  refine Ic.mk_le.mpr ⟨g,dg,fun v w e => Subtype.ext (Fn.ext' fun i => ?_)⟩
  exact congrArg (fun h : Fn M I {x : X // p x} => (h i).val) e

theorem regressive (u : Normal k D s) (l : Ic.mk M I < k)
    (f : A → Fn M I X) (df : Df M f) (p : ∀ᶠ z in D, ∀ i, s z (f z i)) :
    ∃ b, ∀ᶠ z in D, f z = b := by
  let R (i : I) (x : X) := ∀ᶠ z in D, f z i = x
  have d : Df M (fun y : I × X => R y.1 y.2) :=
    u.eventually (p := fun y : I × X => fun z => f z y.1 = y.2) (by fun_prop)
  have ex (i : I) : ∃ x, R i x :=
    u.press (p := fun x z => f z i = x) (by fun_prop)
      (p.mono fun z h => ⟨_,h i,rfl⟩)
  obtain ⟨b,db,t⟩ := choice (R := R) d ex
  exact ⟨⟨b,db⟩,(u.meet l (fun i z => f z i = b i) (by fun_prop) t).mono
    fun _ e => Fn.ext' e⟩

theorem amplify (a : k.Inacc) (l : Ic.mk M I < k) (v : Supports k X) :
    Supports k (Fn M I X) := by
  obtain ⟨U,u⟩ := v
  let t (s : Fn M X Prop) (f : Fn M I X) := ∀ i, s (f i)
  have dt : Df M (fun z : Fn M X Prop × Fn M I X => t z.1 z.2) := by unfold t; fun_prop
  have n : U.NeBot := u.ne
  apply Normal.supports (D := U) (s := t)
  exact ⟨u.toUltra,dt,
    u.small.mono (fun x g => functions_small a l x.df g),
    fun f => u.meet l (fun i x => x (f i)) (by fun_prop) (fun i => u.fine (f i)),
    diagonal u.split dt (regressive u l)⟩

theorem expandBeth (a : k.Inacc) (s : Supports k k.beth.V) :
    PartialSC k k.beth.exp := by
  have v := amplify a (I := Om M) ((Ic.mk_el _).trans_lt a.uncountable) s
  exact ⟨a.uncountable,fun _ _ _ l => v.mono (l.trans (Solovay.stack_code le_rfl))⟩

theorem localSch (a : k.Inacc) (s : Supports k k.beth.V) : k.beth.exp = k.beth.succ :=
  Solovay.sch a ((expandBeth a s).2 _
    ((Ic.mk_V _).trans_le (Ic.succ_le.mpr (Ic.lt_exp _))))

end
end Puente.Bounded
