import Certificado.Descenso

/-!
Cohen conditions are small single-valued graphs, including the empty
graph. The order is reverse inclusion. Disabled coordinates have no bit.
-/
namespace Puente
noncomputable section
variable {M A X : Type} [SetModel M] [Cod M A] [Cod M X] [Small M X] {k : Ic M}

def IsAssignment (k : Ic M) (p : Fn M (X × Prop) Prop) :=
  num M p < k ∧ ∀ x b d, p (x,b) → p (x,d) → b = d

instance : Fact (Df M (IsAssignment (X := X) k)) := by
  constructor
  unfold IsAssignment
  fun_prop

abbrev Cohen (k : Ic M) (X : Type) [Cod M X] [Small M X] :=
  {p : Fn M (X × Prop) Prop // IsAssignment k p}

namespace Cohen

instance : PartialOrder (Cohen k X) where
  le p q := ∀ z, q.val z → p.val z
  le_refl _ _ := id
  le_trans _ _ _ l m z g := l z (m z g)
  le_antisymm _ _ l m := Subtype.ext (Fn.ext' fun z => propext ⟨m z,l z⟩)

instance : DfOrder M (Cohen k X) where
  le' := by change Df M (fun z : Cohen k X × Cohen k X => ∀ x, z.2.val x → z.1.val x); fun_prop

def assigns (p : Cohen k X) (x : X) (b : Prop) := p.val (x,b)
def active (p : Cohen k X) (x : X) := ∃ b, assigns p x b

@[fun_prop] theorem assigns_df {p : A → Cohen k X} {x : A → X} {b : A → Prop} (d : Df M p)
    (dx : Df M x) (db : Df M b) : Df M (fun a => assigns (p a) (x a) (b a)) := by
  unfold assigns; fun_prop

@[fun_prop] theorem active_df {p : A → Cohen k X} {x : A → X} (d : Df M p)
    (dx : Df M x) : Df M (fun a => active (p a) (x a)) := by unfold active; fun_prop

theorem le_iff {p q : Cohen k X} : p ≤ q ↔ ∀ x b, assigns q x b → assigns p x b :=
  ⟨fun l x b => l (x,b),fun l z => l z.1 z.2⟩

theorem small (p : Cohen k X) : num M (active p) < k :=
  (num_range p.val.df (q' := active p) (by fun_prop) (f := Prod.fst) (by fun_prop)
    (fun x ⟨b,e⟩ => ⟨(x,b),e,rfl⟩)).trans_lt p.property.1

theorem graph_num (p : Cohen k X) : num M p.val = num M (active p) := by
  apply le_antisymm
  · refine num_inj p.val.df (by fun_prop) (f := Prod.fst) (by fun_prop)
      (fun z h => ⟨z.2,h⟩) ?_
    rintro ⟨x,b⟩ l ⟨y,d⟩ m (e : x = y)
    subst y
    exact Prod.ext rfl (p.property.2 _ _ _ l m)
  · exact num_range p.val.df (by fun_prop) (f := Prod.fst) (by fun_prop)
      (fun x ⟨b,e⟩ => ⟨(x,b),e,rfl⟩)

theorem bound {l : Ic M} (h : Ic.omega M ≤ l) (s : Ic.mk M X ≤ l) :
    Ic.mk M (Cohen k X) ≤ l.exp := by
  have g : Ic.mk M (X × Prop) ≤ l := Ic.pair_le h s (Prepare.props.trans h)
  refine le_trans (b := Ic.mk M (Fn M (X × Prop) Prop)) (Ic.mk_le.mpr
    ⟨Subtype.val,by fun_prop,Subtype.val_injective⟩) ?_
  rw [← Ic.exp_mk]
  exact Ic.exp_mono g

def empty (h : Ic.omega M < k) : Cohen k X :=
  ⟨⟨fun _ => False,by fun_prop⟩,(num_empty (fun _ => id) _).trans_lt h,fun _ _ _ w => w.elim⟩

end Cohen
end
end Puente
