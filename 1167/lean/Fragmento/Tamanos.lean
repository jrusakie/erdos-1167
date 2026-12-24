import Fragmento.Bonitos
import Fragmento.CadenaMag

/-! Small presentations of the two forcing notions. -/
namespace Puente.Bounded
open Mag
noncomputable section
variable {M X : Type} [SetModel M] [Cod M X] [Small M X] {k χ r : Ic M}

theorem point_size (i : Ic.omega M ≤ k) : Ic.mk M (Point k) ≤ k := by
  have a : num M (fun x => x < cap k) ≤ k := ((width_size _).trans (cap_width _)).le
  have v := num_or i (by fun_prop) (by fun_prop) a ((num_single (cap k)).trans i)
  exact num_all.symm.trans_le ((num_mono (p := fun _ => True) (by fun_prop)
    (q := fun x => x < cap k ∨ x = cap k) (by fun_prop)
    (fun x _ => (Mag.below x).lt_or_eq)).trans v)

theorem mag_size (c : Sequence k χ) : Ic.mk M c.Forcing ≤ k.exp := by
  have s : Ic.mk M (Sub k) ≤ k.exp :=
    Ic.fn_le c.a.inf (point_size c.a.inf) ((prop_small c.a.inf).trans (Ic.lt_exp _).le)
  exact (Ic.mk_le.mpr (show Emb M c.Forcing (Raw k) from
    ⟨Subtype.val,by fun_prop,Subtype.val_injective⟩)).trans
      (Ic.pair_le (c.a.inf.trans (Ic.lt_exp _).le) s s)

theorem cohen_size [Nonempty X] (i : Ic.omega M ≤ r) (l : k ≤ r)
    (u : Ic.mk M X ≤ r.exp) : Ic.mk M (Cohen k X) ≤ r.exp :=
  enums_size i l (Ic.pair_le (i.trans (Ic.lt_exp _).le) u
    ((prop_small i).trans (Ic.lt_exp _).le))
    (f := fun p : Cohen k X => p.val) (by fun_prop) Subtype.val_injective
    (fun p => p.property.1.le)

end
end Puente.Bounded

