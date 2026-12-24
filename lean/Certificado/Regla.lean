import Certificado.Reflejo

/-!
Bounded tests for regularity and the strong limit property. In particular
the definition of the index set used for the preparation is internal.
-/
namespace Puente
open Filter Trace
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M}

theorem Trace.on {x : M} (h : On x) (s : M) : On (pi s x) := by
  constructor
  · intro y hy z hz
    obtain ⟨a,ha,_,rfl⟩ := Trace.mem.mp hy
    obtain ⟨b,hb,g,rfl⟩ := Trace.mem.mp hz
    exact into g (h.1 _ ha _ hb)
  · intro y hy z hz u hu
    obtain ⟨a,ha,_,rfl⟩ := Trace.mem.mp hy
    obtain ⟨b,hb,_,rfl⟩ := Trace.mem.mp hz
    obtain ⟨c,hc,g,rfl⟩ := Trace.mem.mp hu
    exact into g (h.2 _ ha _ hb _ hc)

def BoundTest (x : M) : Prop :=
  ∀ y, y ε pow x → ¬Inj x y → ∃ b, b ε x ∧ ∀ a, a ε y → a ε b

def LimitTest (x : M) : Prop := ∀ y, y ε x → ¬Inj x (pow y)

@[fun_prop] theorem Df.boundTest {x : A → M} (dx : Df M x) :
    Df M (fun a => BoundTest (x a)) := by unfold BoundTest; fun_prop

@[fun_prop] theorem Df.limitTest {x : A → M} (dx : Df M x) :
    Df M (fun a => LimitTest (x a)) := by unfold LimitTest; fun_prop

theorem Ic.sub_repr {y : M} (h : y ε pow k.set) :
    compr (M := M) (fun a : k.V => a.val.val ε y) = y := by
  apply set_ext
  intro b
  rw [mem_compr (by fun_prop : Df M (fun a : k.V => a.val.val ε y))]
  constructor
  · rintro ⟨a,rfl,e⟩
    exact e
  · intro e
    have d := mem_pow.mp h _ e
    exact ⟨⟨⟨b,k.on.mem d⟩,d⟩,rfl,e⟩

theorem Ic.Regular.test (r : k.Regular) : BoundTest k.set := by
  intro y h n
  have l : num M (fun a : k.V => a.val.val ε y) < k := by
    rw [num,Ic.sub_repr h,Ic.card_lt]
    exact n ∘ inj_iff.mpr
  obtain ⟨b,t⟩ := r.bdd (by fun_prop) l
  refine ⟨b.val.val,b.2,fun x hx => ?_⟩
  have g := mem_pow.mp h _ hx
  exact t ⟨⟨_,k.on.mem g⟩,g⟩ hx

theorem Ic.reg_of_test (h : Ic.omega M ≤ k) (t : BoundTest k.set) : k.Regular := by
  refine ⟨h,le_antisymm k.cf_le (le_of_not_gt ?_)⟩
  intro l
  obtain ⟨p,hp,e⟩ := k.cof_set
  have hy : compr p ε pow k.set := by
    apply mem_pow.mpr
    intro x hx
    obtain ⟨a,rfl,_⟩ := (mem_compr p.df).mp hx
    exact a.property
  have n : ¬Inj k.set (compr p) := by
    rw [inj_iff,← Ic.card_le,Ic.card_set,not_le]
    exact e.trans_lt l
  obtain ⟨b,hb,g⟩ := t _ hy n
  let a : k.V := ⟨⟨_,k.on.mem hb⟩,hb⟩
  obtain ⟨x,hx,w⟩ := hp a
  exact w.not_gt (show x < a from g _ ((cd_mem_compr p.df).mpr hx))

theorem Ic.inacc_iff : k.Inacc ↔ Ic.omega M < k ∧ BoundTest k.set ∧ LimitTest k.set := by
  constructor
  · intro h
    refine ⟨h.uncountable,h.test,fun y hy => ?_⟩
    have e := h.limit _ ((Ic.mem_iff (k.on.mem hy) k).mp hy)
    rwa [inj_iff,← Ic.card_le,card_set,not_le,← exp_eq]
  · rintro ⟨h,g,e⟩
    refine ⟨reg_of_test h.le g,h,fun i hi => ?_⟩
    have n := e _ (Ic.lt_def.mp hi)
    rwa [inj_iff,← Ic.card_le,card_set,not_le] at n

@[fun_prop] theorem Df.inacc {f : A → Ic M} (df : Df M f) : Df M (fun a => (f a).Inacc) := by
  simp only [Ic.inacc_iff]
  fun_prop

theorem Trace.fixed {s x : M} (h : ∀ a, a ε x → ∀ b, b ε a → b ε x)
    (e : incl x s) : pi s x = x := by
  have aux : ∀ y : M, incl y x → pi s y = y := by
    refine mem_ind (p := fun y => incl y x → pi s y = y) (by fun_prop) ?_
    intro y ih g
    apply set_ext
    intro b
    rw [Trace.mem]
    constructor
    · rintro ⟨z,hz,_,rfl⟩
      rwa [ih z hz (h _ (g _ hz))]
    · intro l
      exact ⟨b,l,e _ (g _ l),(ih _ l (h _ (g _ l))).symm⟩
  exact aux _ (incl.refl _)

end
end Puente
