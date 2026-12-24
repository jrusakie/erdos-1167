import Certificado.Columnas

/-! A family of symmetric, triangle-free relations meeting every large
coded set at all sufficiently late points. The indices of relations
are allowed to overlap. A triple colouring will choose one witness. -/
namespace Puente.Transversal
open StdTypes Set
noncomputable section
variable {M : Type} [SetModel M] {t : Ic M}

abbrev Row (t : Ic M) := Fn M t.cf.V (Bound t)
abbrev Family (t : Ic M) := Fn M t.succ.V (Row t)

def GoodRow (m : t.cf.V → Ic M) (z : t.succ.V) (B : Row t) :=
  ∀ i, num M (B i) ≤ m i ∧ ∀ x, B i x → x < z

def Links (K : t.succ.V → t.cf.V → Batch t) (z : t.succ.V) (p : Family t) (B : Row t) :=
  ∀ i, (∀ x y, B i x → B i y → x < y → y < z → ¬ p y i x) ∧
    ∀ g, K z i g → ∃ x, B i (g x)

theorem links (lc : ArithmeticAt t)
    {m : t.cf.V → Ic M} {K : t.succ.V → t.cf.V → Batch t} (h : Schedule t m K) :
    ∃ B : Family t, ∀ z, GoodRow m z (B z) ∧ Links K z B (B z) := by
  have dm := h.dm
  have dk := h.dK
  let b₀ : Row t := ⟨fun _ => ⟨fun _ => False,by fun_prop⟩,by apply Df.lam; fun_prop⟩
  refine (IWO.wo (M := M) (α := t.succ.V)).history b₀
    (R := fun z p y => GoodRow m z y ∧ Links K z p y) (by unfold GoodRow Links; fun_prop) ?_ ?_
  · rintro z p q eq B ⟨hm,hB⟩
    refine ⟨hm,fun i => ⟨?_,(hB i).2⟩⟩
    -- Earlier rows are the only ones queried. The guard follows from
    -- the row condition for rows we actually construct.
    intro x y hx hy xy yz
    rw [← eq y yz]
    exact (hB i).1 x y hx hy xy yz
  · intro z p hp
    have ex (i : t.cf.V) : ∃ T : Bound t, (num M T ≤ m i ∧ ∀ x, T x → x < z) ∧
        (∀ x y, T x → T y → x < y → ¬ p y i x) ∧ ∀ g, K z i g → ∃ x, T (g x) := by
      let R (x y : t.succ.V) := y < z ∧ x < y ∧ p y i x
      have bd (y : t.succ.V) : num M (fun x => R x y) ≤ m i := by
        by_cases l : y < z
        · exact (num_mono (by unfold R; fun_prop) (p y i).df (fun _ hx => hx.2.2)).trans ((hp y l).1 i).1
        · have e := (m i).V_pos (h.bounds i).1
          exact (bound_num (by unfold R; fun_prop) (f := fun _ => e.some) (by fun_prop)
            (fun _ hx => (l hx.1).elim)).trans_eq (Ic.mk_V _)
      obtain ⟨T,sz,sub,free,due⟩ := select lc (h.bounds i).1 (h.bounds i).2 z
        (K z i) (h.size z i) (h.injective z i) (h.prior z i)
        (R := R) (by unfold R; fun_prop) (fun _ hr => (lt_irrefl _) hr.2.1) bd
      exact ⟨T,⟨sz,sub⟩,fun x y hx hy xy r => free x y hx hy ⟨sub y hy,xy,r⟩,due⟩
    obtain ⟨F,dF,hF⟩ := choice (M := M) (R := fun i (T : Bound t) =>
      (num M T.toFun ≤ m i ∧ ∀ x, T x → x < z) ∧
        (∀ x y, T x → T y → x < y → ¬ p y i x) ∧ ∀ g, K z i g → ∃ x, T (g x))
      (by fun_prop) ex
    exact ⟨⟨F,dF⟩,fun i => (hF i).1,fun i => ⟨fun x y hx hy xy _ => (hF i).2.1 x y hx hy xy,
      (hF i).2.2⟩⟩

end
end Puente.Transversal
