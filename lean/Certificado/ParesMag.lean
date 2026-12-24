import Certificado.ContinuoMag
import Certificado.Obstaculo

/-! The two negative alternatives for pairs in a Magidor extension.
All colours, including nonstandard ones, are covered. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section

def NoPairs (M A : Type) [SetModel M] [Cod M A] [Small M A] [LinearOrder A]
    {C : Type} [Cod M C] (z : C) :=
  ∃ f : A → A → C, Df M (fun t : A × A => f t.1 t.2) ∧
    (∀ i, i ≠ z → ∀ x y w, x < y → y < w → f x y = i → f x w = i → f y w = i → False) ∧
    ∀ p : A → Prop, Df M p → Ic.mk M A ≤ num M p →
      ∃ x y, p x ∧ p y ∧ x < y ∧ f x y ≠ z

namespace Mag.Sequence
variable {M : Type} [SetModel M] {k χ : Ic M} {c : Mag.Sequence k χ}
  (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem bins :
    ∃ π : Ck M G k.V → Ck M G χ.V, Df (Ext M G) π ∧ Monotone π ∧
      ∀ i, ∃ a, ∀ x, π x ≤ i → x < a := by
  obtain ⟨f,df,m,l,_⟩ := climbs G
  obtain ⟨π,dπ,h⟩ := choice (M := Ext M G)
    (R := fun x i => x < f i ∧ ∀ j, x < f j → i ≤ j) (by fun_prop)
    (fun x => IWO.min (M := Ext M G) (p := fun i => x < f i) (by fun_prop) (l x))
  exact ⟨π,dπ,fun x y e => (h x).2 _ (e.trans_lt (h y).1),
    fun i => ⟨f i,fun x e => (h x).1.trans_le (m.monotone e)⟩⟩

variable [Countable M]

theorem obstruction {f : χ.V → χ.V → Om M} (h : Obstacle χ f) :
    NoPairs (Ext M G) (Ck M G k.V) (up Om.zero : Ck M G (Om M)) := by
  obtain ⟨π,dπ,m,b⟩ := bins G
  let F (x y : Ck M G k.V) : Ck M G (Om M) :=
    if π x = π y then up Om.zero else up (f (dn (π x)) (dn (π y)))
  have df : Df (Ext M G) (fun z : Ck M G k.V × Ck M G k.V => F z.1 z.2) := by
    have d := (Df.lift (G := G) h.df).comp (Df.pr₂ (G := G) (α := χ.V) (β := χ.V))
    have v := d.comp (f := fun z : Ck M G k.V × Ck M G k.V => (π z.1,π z.2)) (by fun_prop)
    unfold F
    exact Df.ite (by fun_prop) (by fun_prop) v
  have pos (x y) (l : x < y) (i) (v : i ≠ up Om.zero) (u : F x y = i) :
      dn (π x) < dn (π y) ∧ f (dn (π x)) (dn (π y)) = dn i := by
    have n : π x ≠ π y := fun e => v (u.symm.trans (by simp [F,e]))
    exact ⟨(m l.le).lt_of_ne n,congrArg dn (show up _ = i by simpa [F,n] using u)⟩
  refine ⟨F,df,?_,?_⟩
  · intro i v x y w a l u r s
    obtain ⟨xy,eq⟩ := pos _ _ a _ v u
    obtain ⟨yw,ey⟩ := pos _ _ l _ v s
    exact h.tri _ (fun e => v (Ck.ext e)) _ _ _ xy yw eq (pos _ _ (a.trans l) _ v r).2 ey
  intro p d l
  let Y (i : Ck M G χ.V) := ∃ x, p x ∧ π x = i
  have dy : Df (Ext M G) Y := by unfold Y; fun_prop
  have oy := old_pred G ((Ic.mk_V _).trans_le (Ic.lt_exp χ).le) dy
  have co : Cof (fun i => Y (up i)) := by
    intro i
    by_contra v
    obtain ⟨a,u⟩ := b (up i)
    have s := (num_lift G (p := fun x => x < dn a) (by fun_prop)).trans_lt
      (no_fold G _ (by rw [Ic.mk_el]; exact Ic.V_lt _))
    exact l.not_gt ((num_mono d (by fun_prop : Df (Ext M G) (fun x => x < a))
      (fun x hx => u x (le_of_not_gt (fun z => v ⟨dn (π x),⟨x,hx,rfl⟩,le_of_lt z⟩)))).trans_lt s)
  obtain ⟨i,j,⟨x,hx,a⟩,⟨y,hy,u⟩,lt,n⟩ := h.hit _ oy co
  have q : π x < π y := a.trans_lt ((show (up i : Ck M G χ.V) < up j from lt).trans_eq u.symm)
  refine ⟨x,y,hx,hy,lt_of_not_ge (fun e => q.not_ge (m e)),?_⟩
  unfold F
  rw [ite_eq_right q.ne,a,u]
  exact fun e => n (congrArg dn e)

end Mag.Sequence
end
end Puente
