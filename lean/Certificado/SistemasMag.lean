import Certificado.Protegido

/-! A family of regular names with their uniformly chosen measure-one
sets. At a fixed level the masked names have small range. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S I A : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  [Cod M A] {k χ : Ic M} {c : Sequence k χ} {a : k.V} {p q : Raw k}

structure Names (c : Sequence k χ) (I S : Type) [Cod M I] [Cod M S] [Small M S] where
  code : Fn M I (Code k S)
  name : ∀ i, c.Name (cap k) (code i)
  guard : Fn M I (Sub k)
  pure : ∀ i, c.Pure (cap k) (code i) (guard i)
  size : Ic.mk M S < k

theorem collect (s : Ic.mk M S < k) {f : I → Code k S}
    (d : Df M f) (h : ∀ i, c.Name (cap k) (f i)) :
    ∃ T : Names c I S, ∀ i, T.code i = f i := by
  obtain ⟨B,e,g⟩ := choice (M := M) (R := fun i b => c.Pure (cap k) (f i) b)
    (by fun_prop) (fun i => (h i).pure fun _ => s.trans_eq (cap_width k).symm)
  exact ⟨⟨⟨f,d⟩,h,⟨B,e⟩,g,s⟩,fun _ => rfl⟩

namespace Names
variable (T : Names c I S)

def low (i : I) (a : k.V) := c.lowerCode (T.code i) (T.guard i) a

@[fun_prop] theorem df_low {f : A → I} {g : A → k.V} (d : Df M f) (e : Df M g) :
    Df M (fun x => T.low (f x) (g x)) := by unfold low; fun_prop

omit [Small M I] in
theorem valid (i : I) (a : k.V) : c.Name (inc a) (T.low i a) := (T.pure i).lower (T.name i) _

omit [Small M I] in
theorem read (i : I) (d : c.Adm (cap k) p) (m : p.1 (inc a)) (s : Safe p a (T.guard i))
    {x : S} : T.code i (p,x) ↔ T.low i a (cut (inc a) p,x) :=
  (T.pure i).iff_lower (T.name i) d m s

def asGraph (a : k.V) (t : Code k S) : Fn M (c.Cond (inc a) × S) Prop :=
  ⟨fun z => t (z.1.val,z.2),by fun_prop⟩

theorem small (a : k.V) : num M (fun x => ∃ i, T.low i a = x) < k := by
  have l : Ic.mk M (c.Cond (inc a)) < k := by
    have e := c.card_low (inc_lt a)
    rwa [num_sub] at e
  have r := c.a.fn (c.a.prod l T.size) (Prepare.props.trans_lt c.a.uncountable)
  refine (bound_num (by fun_prop) (f := asGraph (c := c) a)
    (by unfold asGraph; apply Df.lam; fun_prop) ?_).trans_lt r
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
  apply Fn.ext'
  rintro ⟨p,x⟩
  apply propext
  constructor
  · intro h
    exact Eq.mp (congrFun (congrArg Fn.toFun e) (⟨p,h.1⟩,x)) h
  intro h
  exact Eq.mpr (congrFun (congrArg Fn.toFun e) (⟨p,h.1⟩,x)) h

end Names
end
end Puente.Mag.Sequence
