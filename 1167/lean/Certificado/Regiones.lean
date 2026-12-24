import Certificado.ColumnasNivel

/-! The recursion over levels. At level a take all earlier regions
and, for every centre in their union, the first a points from each of
the three columns. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] {k : Ic M}

abbrev Regions (k : Ic M) (W : Type) [Cod M W] [Small M W] := Fn M k.V (Region M W)

def past (y : W) (R : Regions k W) (a : k.V) : Region M W :=
  ⟨fun z => z = y ∨ ∃ b, b < a ∧ R b z,by fun_prop⟩

def expand (F : Fin 3 → Columns k W) (a : k.V) (B : Region M W) : Region M W :=
  ⟨fun x => B x ∨ ∃ i : Fin 3, ∃ y j, B y ∧ j < a ∧ read F i (a,y,B) j = x,by fun_prop⟩

variable (y : W) (F : Fin 3 → Columns k W) (a : k.V) (B : Region M W)

theorem past_small (h : k.Inacc) (R : Regions k W) (s : ∀ b, b < a → num M (R b) < k) :
    num M (past y R a) < k := by
  refine num_union h.uncountable (by fun_prop) (by fun_prop)
    ((num_single y).trans_lt h.uncountable) ?_
  exact num_cover_lt h.uncountable (by fun_prop) (by fun_prop)
    (R := fun i z => R i z) (by fun_prop)
    ((Ic.V_lt a).trans_eq h.eq.symm) s (fun _ x => x)

theorem expand_small (h : k.Inacc) (s : num M B < k) : num M (expand F a B) < k := by
  have t := num_prod h B.df (by fun_prop) s (Ic.V_lt a)
  have f := (show num M (fun _ : Fin 3 => True) < k from
    num_all.trans_lt ((Ic.nat_lt_omega M 3).trans h.uncountable))
  have g := num_prod h (by fun_prop) (by fun_prop) f t
  refine num_union h.uncountable B.df (by fun_prop) s ?_
  refine (num_range (by fun_prop) (by fun_prop)
    (f := fun z : Fin 3 × W × k.V => read F z.1 (a,z.2.1,B) z.2.2)
    (by fun_prop) ?_).trans_lt g
  rintro _ ⟨i,z,j,u,v,rfl⟩
  exact ⟨(i,z,j),⟨trivial,u,v⟩,rfl⟩

structure Pool (y : W) (F : Fin 3 → Columns k W) where
  R : Regions k W
  small : ∀ a, num M (R a) < k
  eq : ∀ a, R a = expand F a (past y R a)

theorem pool (h : k.Inacc) : Nonempty (Pool y F) := by
  let T (a : k.V) (R : Regions k W) (r : Region M W) :=
    num M r < k ∧ r = expand F a (past y R a)
  have d : Df M (fun z : k.V × Regions k W × Region M W => T z.1 z.2.1 z.2.2) := by
    unfold T expand past
    fun_prop
  obtain ⟨R,g⟩ := (IWO.wo (M := M) (α := k.V)).history ⟨fun _ => False,by fun_prop⟩
    (R := T) d (by
      intro a f g m r e
      have l : past y f a = past y g a := by
        apply Fn.ext'
        intro z
        exact propext (or_congr_right (exists_congr fun i => and_congr_right fun h => by rw [m i h]))
      unfold T at e ⊢
      rwa [← l]) (fun a R hR => ⟨_,expand_small F a _ h (past_small y a h R
        (fun i l => (hR i l).1)),rfl⟩)
  exact ⟨⟨R,fun a => (g a).1,fun a => (g a).2⟩⟩

variable {y F a}
namespace Pool
variable (p : Pool y F)
def before (a : k.V) := past y p.R a
theorem tiny (h : k.Inacc) (a : k.V) : num M (p.before a) < k :=
  past_small y _ h p.R (fun b _ => p.small b)
theorem root (a : k.V) : p.before a y := .inl rfl
theorem earlier {b : k.V} (l : b < a) {z : W} (s : p.R b z) : p.before a z :=
  .inr ⟨b,l,s⟩
theorem include_before {z : W} (s : p.before a z) : p.R a z := by
  rw [p.eq]
  exact .inl s
theorem include_column {z : W} (s : p.before a z) {j : k.V} (l : j < a) (i : Fin 3) :
    p.R a (F i (a,z,p.before a) j) := by
  rw [p.eq]
  exact .inr ⟨i,z,j,s,l,rfl⟩
end Pool
end
end Puente.Points
