import Certificado.Separacion

/-!
Internal product, power and union bounds. A single bound on a small
family below a singular cardinal requires fewer than its cofinality
many indices. This is the restriction used in the tree argument.
-/
namespace Puente
open StdTypes Set
noncomputable section

def CHolds (M : Type) [SetModel M] := ∀ k : Ic M, Ic.omega M ≤ k → k.exp = k.succ

variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {k l : Ic M} {p : A → Prop} {q : B → Prop}

namespace Ic

theorem exp_mono (h : k ≤ l) : k.exp ≤ l.exp :=
  card_le.mpr ((pow_emb _).trans ((mono h).pow.trans (emb_pow _)))

theorem pair_le (hi : omega M ≤ k) (s : mk M A ≤ k) (t : mk M B ≤ k) : mk M (A × B) ≤ k := by
  have a : Emb M A k.V := mk_le.mp (s.trans_eq (mk_V _).symm)
  have b : Emb M B k.V := mk_le.mp (t.trans_eq (mk_V _).symm)
  exact (mk_le.mpr ((a.prod b).trans (hessenberg (k.V_infinite hi)))).trans_eq (mk_V _)

theorem fn_le (hi : omega M ≤ k) (s : mk M A ≤ k) (t : mk M B ≤ k.exp) :
    mk M (Fn M A B) ≤ k.exp := by
  have a : Emb M A k.V := mk_le.mp (s.trans_eq (mk_V _).symm)
  have e : mk M (Fn M k.V Prop) = k.exp := by rw [← exp_mk,mk_V]
  have b := mk_le.mp (t.trans_eq e.symm)
  exact (mk_le.mpr (Emb.fn (Sq.of_inf (k.V_infinite hi)) a b)).trans_eq e

theorem ch_bound (ch : CHolds M) (hi : omega M < k) (s : mk M A < k) (t : mk M B < k) :
    mk M (Fn M A B) ≤ k := by
  let m := max (omega M) (max (mk M A) (mk M B))
  have hm : omega M ≤ m := le_max_left _ _
  have l : m < k := max_lt hi (max_lt s t)
  exact (fn_le hm ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (lt_exp _).le)).trans
      ((ch _ hm).trans_le (succ_le.mpr l))

theorem cf_bound (hi : omega M ≤ k) (dp : Df M p) (h : num M p < k.cf)
    {f : A → Ic M} (df : Df M f) (s : ∀ a, p a → f a < k) :
    ∃ b : Ic M, b < k ∧ ∀ a, p a → f a ≤ b := by
  have := k.V_pos hi
  obtain ⟨g,dg,hg⟩ := choose_part (M := M) (p := p) (R := fun a (x : k.V) => x.val = (f a).val)
    dp (by fun_prop) (fun a ha => ⟨⟨_,s a ha⟩,rfl⟩)
  obtain ⟨b,hb⟩ := cf_bdd_on dp h dg
  refine ⟨card b.val.val,(mem_iff b.val.property k).mp b.2,fun a ha => ?_⟩
  have u : (f a).val < b.val := (hg a ha).symm.trans_lt (hb a ha)
  exact (card_set _).symm.trans_le (card_le.mpr (Od.mono u.le))

theorem strong (ch : CHolds M) [StableOmega M] (h : k.Singular) {a : Ic M} (l : a < k) :
    a.exp < k := by
  have w := max_lt h.gt l
  exact (exp_mono (le_max_right _ _)).trans_lt
    ((ch _ (le_max_left _ _)).trans_lt (h.limit (le_max_left _ _) w))

theorem strong_fn (ch : CHolds M) [StableOmega M] (h : k.Singular)
    (s : mk M A < k) (t : mk M B < k) : mk M (Fn M A B) < k := by
  have w := max_lt h.gt (max_lt s t)
  exact (fn_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (lt_exp _).le)).trans_lt (strong ch h w)

end Ic

theorem num_cover_lt (hi : Ic.omega M < k) (dp : Df M p) (dq : Df M q) {R : A → B → Prop}
    (dR : Df M (fun z : A × B => R z.1 z.2)) (hp : num M p < k.cf)
    (hr : ∀ a, p a → num M (R a) < k) (h : ∀ b, q b → ∃ a, p a ∧ R a b) :
    num M q < k := by
  obtain ⟨m,l,e⟩ := Ic.cf_bound hi.le dp hp (f := fun a => num M (R a)) (by fun_prop) hr
  have g := max_lt hi (max_lt (hp.trans_le (Ic.cf_le _)) l)
  exact (num_cover (le_max_left _ _) dp dq dR ((le_max_left _ _).trans (le_max_right _ _))
    (fun a ha => (e a ha).trans ((le_max_right _ _).trans (le_max_right _ _))) h).trans_lt g

theorem num_cover_reg [StableOmega M] (hi : k.Regular) (dp : Df M p) (dq : Df M q) {R : A → B → Prop}
    (dR : Df M (fun z : A × B => R z.1 z.2)) (hp : num M p < k)
    (hr : ∀ a, p a → num M (R a) < k) (h : ∀ b, q b → ∃ a, p a ∧ R a b) :
    num M q < k := by
  rcases hi.inf.eq_or_lt with e|l
  · subst k
    have pf : {x | p x}.Finite := by
      by_contra hn
      exact not_lt_of_ge ((num_inf (p := {x | p x}) dp).mpr hn) hp
    have rf : ∀ a ∈ {x | p x}, {y | R a y}.Finite := by
      intro a ha
      by_contra hn
      exact not_lt_of_ge ((num_inf (p := {y | R a y}) (dR.sec a)).mpr hn) (hr a ha)
    apply lt_of_not_ge
    intro hn
    refine ((num_inf (p := {y | q y}) dq).mp hn) ((pf.biUnion rf).subset ?_)
    intro y hy
    obtain ⟨a,ha,hay⟩ := h y hy
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hay⟩⟩
  · exact num_cover_lt l dp dq dR (hp.trans_eq hi.eq.symm) hr h

theorem big_fibre [StableOmega M] (hi : k.Regular) (dp : Df M p) {f : A → B} (df : Df M f)
    (dq : Df M q) (hq : num M q < k) (h : ∀ x, p x → q (f x)) (big : k ≤ num M p) :
    ∃ y, q y ∧ k ≤ num M (fun x => p x ∧ f x = y) := by
  by_contra! h'
  exact not_lt_of_ge big (num_cover_reg hi dq dp (R := fun y x => p x ∧ f x = y)
    (by fun_prop) hq h' fun x hx => ⟨_,h _ hx,hx,rfl⟩)

theorem fibre [StableOmega M] (hi : k.Regular) (dp : Df M p) {f : A → B} (df : Df M f)
    (hq : Ic.mk M B < k) (big : k ≤ num M p) :
    ∃ y, k ≤ num M (fun x => p x ∧ f x = y) := by
  obtain ⟨y,_,h⟩ := big_fibre hi dp df (q := fun _ => True) (by fun_prop)
    (num_all.trans_lt hq) (fun _ _ => trivial) big
  exact ⟨_,h⟩

end
end Puente
