import Certificado.Insertar

/-! All conditions strictly below a fixed point of a measured
initial segment form a small set. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M}
  {c : Sequence k χ} {e a b : Point k} {i : χ.V}

abbrev Prefix (a : Point k) := {y // y < a}
def restrict (a : Point k) (p : Sub k) : Fn M (Prefix a) Prop :=
  ⟨fun y => p y.val,by fun_prop⟩

@[fun_prop] theorem df_restrict {u : A → Sub k} (d : Df M u) :
    Df M (fun x => restrict a (u x)) := by unfold restrict; apply Df.lam; fun_prop

theorem restrict_inj {p q : Sub k} (h : ∀ x, p x → x < a) (g : ∀ x, q x → x < a)
    (l : restrict a p = restrict a q) : p = q := by
  refine Fn.ext (funext fun x => ?_)
  by_cases b : x < a
  · exact congrFun (congrArg Fn.toFun l) ⟨x,b⟩
  exact propext (iff_of_false (fun j => b (h x j)) (fun j => b (g x j)))

theorem cond_bound (c : Sequence k χ) (a : Point k) :
    num M (c.Adm a) ≤ (max (Ic.omega M) (width a)).exp := by
  have sm : Ic.mk M (Fn M (Prefix a) Prop) ≤ (max (Ic.omega M) (width a)).exp := by
    rw [← Ic.exp_mk]
    apply Ic.exp_mono
    have e := width_size a
    rw [num_sub] at e
    exact e.trans_le (le_max_right _ _)
  have f : Df M (fun p : Raw k => (restrict a p.1,restrict a p.2)) := by fun_prop
  refine (bound_num (by fun_prop) f ?_).trans (Ic.pair_le
    ((le_max_left _ _).trans (Ic.lt_exp _).le) sm sm)
  intro p h q g e
  exact Prod.ext (restrict_inj (fun _ => h.below) (fun _ => g.below) (congrArg Prod.fst e))
    (restrict_inj h.lt g.lt (congrArg Prod.snd e))

theorem Active.card (h : c.Active e i) (l : a < e) : num M (c.Adm a) < width e := by
  have f := h.n
  have d := (Ic.lt_exp _).trans (f.strong _ l)
  have w := c.high.trans ((Ic.lt_exp _).trans f.large)
  exact (c.cond_bound a).trans_lt (f.limit _ (max_lt w d))

theorem card_low (c : Sequence k χ) (l : a < cap k) : num M (c.Adm a) < k := by
  have i := (χ.V_pos c.high.le).some
  exact ((c.active_cap i).card l).trans_eq (cap_width _)

end
end Puente.Mag.Sequence
