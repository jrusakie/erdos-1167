import Certificado.Iniciales

/-!
Cofinality by internal unbounded subsets. A small external enumeration
of a countable model does not give a small cofinal map in the model.
-/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] [Small M A] {k : Ic M}

def Cof {X : Type} [LinearOrder X] (p : X → Prop) : Prop := ∀ x, ∃ y, p y ∧ x ≤ y

@[fun_prop] theorem Df.cof {X : Type} [Cod M X] [Small M X] [LinearOrder X] [IWO M X]
    {Z : Type} [Cod M Z] {p : Z → X → Prop} (d : Df M (fun z : Z × X => p z.1 z.2)) :
    Df M (fun z => Cof (p z)) := by unfold Cof; fun_prop

theorem not_cof {X : Type} [LinearOrder X] {p : X → Prop} :
    ¬ Cof p ↔ ∃ x, ∀ y, p y → y < x := by simp [Cof,not_le]

namespace Ic

theorem cof_ex (k : Ic M) :
    ∃ c : Ic M, (∃ p : Fn M k.V Prop, Cof p ∧ num M p = c) ∧
      ∀ a, (∃ p : Fn M k.V Prop, Cof p ∧ num M p = a) → c ≤ a := by
  refine IWO.min (M := M) (p := fun c => ∃ p : Fn M k.V Prop, Cof p ∧ num M p = c)
    (by fun_prop) ?_
  exact ⟨_,⟨fun _ => True,by fun_prop⟩,fun x => ⟨x,trivial,le_rfl⟩,rfl⟩

def cf (k : Ic M) : Ic M := (cof_ex k).choose

theorem cof_set (k : Ic M) : ∃ p : Fn M k.V Prop, Cof p ∧ num M p = k.cf :=
  (cof_ex k).choose_spec.1

theorem cf_le_num {p : k.V → Prop} (dp : Df M p) (h : Cof p) : k.cf ≤ num M p :=
  (cof_ex k).choose_spec.2 _ ⟨⟨p,dp⟩,h,rfl⟩

theorem cf_le (k : Ic M) : k.cf ≤ k := by
  obtain ⟨p,_,e⟩ := cof_set k
  rw [← e]
  exact (num_le p.df).trans_eq (mk_V _)

theorem cf_bdd {p : k.V → Prop} (dp : Df M p) (h : num M p < k.cf) :
    ∃ x, ∀ y, p y → y < x := not_cof.mp fun c => not_lt_of_ge (cf_le_num dp c) h

theorem cf_bdd_on {p : A → Prop} (dp : Df M p) (h : num M p < k.cf)
    {f : A → k.V} (df : Df M f) : ∃ b, ∀ x, p x → f x < b := by
  have di := df_image (p := {x | p x}) dp df
  have s := num_range dp di df (fun y hy => hy)
  obtain ⟨b,hb⟩ := cf_bdd di (s.trans_lt h)
  exact ⟨b,fun x hx => hb _ ⟨x,hx,rfl⟩⟩

theorem cf_bdd_map (h : mk M A < k.cf) {f : A → k.V} (df : Df M f) :
    ∃ b, ∀ x, f x < b := by
  obtain ⟨b,hb⟩ := cf_bdd_on (p := fun _ => True) (by fun_prop) (num_all.trans_lt h) df
  exact ⟨b,fun x => hb _ trivial⟩

theorem cofinal_map (hi : omega M ≤ k) :
    ∃ f : k.cf.V → k.V, Df M f ∧ ∀ x, ∃ i, x ≤ f i := by
  obtain ⟨p,hp,e⟩ := cof_set k
  have : Fact (Df M p.toFun) := ⟨p.df⟩
  have : Nonempty {a // p a} := by
    obtain ⟨x,hx,_⟩ := hp (k.V_pos hi).some
    exact ⟨⟨x,hx⟩⟩
  rw [num_sub] at e
  obtain ⟨g,dg,s⟩ := (mk_le.mp (e.trans (mk_V k.cf).symm).le).surj
  refine ⟨fun x => (g x).1,by fun_prop,fun x => ?_⟩
  obtain ⟨y,hy,l⟩ := hp x
  obtain ⟨i,ei⟩ := s ⟨y,hy⟩
  exact ⟨i,by change x ≤ (g i).val; rw [ei]; exact l⟩

structure Regular (k : Ic M) : Prop where
  inf : omega M ≤ k
  eq : k.cf = k

structure Singular (k : Ic M) : Prop where
  inf : omega M ≤ k
  lt : k.cf < k

theorem dichotomy (hi : omega M ≤ k) : k.Regular ∨ k.Singular :=
  (cf_le k).eq_or_lt.imp (fun e => ⟨hi,e⟩) (fun l => ⟨hi,l⟩)

theorem Regular.bdd (h : k.Regular) {p : k.V → Prop} (dp : Df M p) (s : num M p < k) :
    ∃ b, ∀ x, p x → x < b := cf_bdd dp (by rw [h.eq]; exact s)

theorem Regular.bdd_on (h : k.Regular) {p : A → Prop} (dp : Df M p) (s : num M p < k)
    {f : A → k.V} (df : Df M f) : ∃ b, ∀ x, p x → f x < b :=
  cf_bdd_on dp (by rw [h.eq]; exact s) df

theorem Regular.bdd_map (h : k.Regular) (s : Ic.mk M A < k) {f : A → k.V} (df : Df M f) :
    ∃ b, ∀ x, f x < b := cf_bdd_map (by rw [h.eq]; exact s) df

theorem Regular.large (h : k.Regular) {p : k.V → Prop} (dp : Df M p) (u : Cof p) : k ≤ num M p :=
  h.eq.ge.trans (cf_le_num dp u)

theorem full_cof {p : k.V → Prop} (dp : Df M p)
    (h : k ≤ num M p) : Cof p := by
  by_contra hn
  obtain ⟨x,hx⟩ := not_cof.mp hn
  exact not_lt_of_ge h ((num_mono dp (by fun_prop : Df M (fun y => y < x)) hx).trans_lt (V_lt x))

variable [StableOmega M]

theorem cf_inf (hi : omega M ≤ k) : omega M ≤ k.cf := by
  obtain ⟨p,hp,e⟩ := cof_set k
  rw [← e]
  apply (num_inf (p := {x | p x}) p.df).mpr
  intro hf
  obtain ⟨x,hx,_⟩ := hp (k.V_pos hi).some
  obtain ⟨z,_,hz⟩ := Set.Finite.exists_maximalFor id _ hf ⟨x,hx⟩
  obtain ⟨y,hy⟩ := V_gt hi z
  obtain ⟨w,hw,g⟩ := hp y
  exact not_le.mpr (hy.trans_le g) (hz hw (hy.le.trans g))

theorem regular_omega (M : Type) [SetModel M] [StableOmega M] : Regular (omega M) :=
  ⟨le_rfl,le_antisymm (cf_le _) (cf_inf le_rfl)⟩

theorem regular_succ (hi : omega M ≤ k) : k.succ.Regular := by
  refine ⟨hi.trans (lt_succ _).le,le_antisymm (cf_le _) (succ_le.mpr (lt_of_not_ge ?_))⟩
  intro h
  obtain ⟨p,c,e⟩ := cof_set k.succ
  have big := num_cover hi p.df (q := fun _ : k.succ.V => True) (by fun_prop)
    (R := fun y x => x ≤ y) (by fun_prop) (e.trans_le h)
    (fun y _ => lt_succ_iff.mp (V_le (hi.trans (lt_succ k).le) y)) (fun b _ => c b)
  rw [num_all,mk_V] at big
  exact not_le.mpr (lt_succ k) big

theorem Singular.gt (h : k.Singular) : omega M < k := (cf_inf h.inf).trans_lt h.lt

theorem Singular.limit (h : k.Singular) {a : Ic M} (ha : omega M ≤ a) (l : a < k) :
    a.succ < k := by
  refine lt_of_le_of_ne (succ_le.mpr l) ?_
  rintro rfl
  exact h.lt.ne (regular_succ ha).eq

end Ic
end
end Puente
