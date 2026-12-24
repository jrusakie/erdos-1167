import Fragmento.Interior

/-!
For every fixed finite degree the hypothesis at a strong limit
implies the existence of smaller cardinals of that degree, unbounded
in k. Each application uses a single bounded formula.
-/
namespace Puente.Bounded.Slice
open Erdos1167.Certificate OAI.PartitionConsistency Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k b : Ic M} {Y : M}

namespace Closed
def pwr (c : Closed Y) (i : El Y) : El Y := ⟨pow i.val,c.powers i.property⟩

theorem iterate (c : Closed Y) (i : El Y) (n : ℕ) :
    (c.pwr^[n] i).val = Prepare.coords n i.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Prepare.coords,Function.iterate_succ_apply']
    exact congrArg pow ih

theorem layer (c : Closed Y) (i : El Y) (n : ℕ) :
    eval (fun x => x ε Y) ![i.val,i.val] (Finite.layers n) ↔
      Supports (Ic.card i.val) (El (Prepare.coords n i.val)) := by
  have a : Subtype.val ∘ (![i,i] : Fin 2 → El Y) = ![i.val,i.val] := by
    funext j
    fin_cases j <;> rfl
  rw [← a,← interpret]
  have u := Finite.layers_iff (rel Y) c.pwr (fun K A : El Y =>
    Supports (Ic.card K.val) (El A.val)) (fun v => (Erdos1167.FO.Controls.realize_isPow _ v 2 1).trans
      (c.frame.power.trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)) (fun v => (Local.one_iff _ v 0 1).trans c.measured)
    n ![i,i]
  rw [← c.iterate i n]
  exact u

end Closed

theorem degree_iff (k : Ic M) (l : Ic.omega M < k) (n : ℕ) :
    PartialSC k (k.tower n) ↔ Supports (Ic.card k.set) (El (Prepare.coords n k.set)) := by
  rw [Ic.card_set]
  constructor
  · intro h
    exact h.2 _ (by rw [Ic.mk_el,Finite.size,Ic.card_set])
  · intro h
    refine ⟨l,fun A _ _ v => h.mono ?_⟩
    rwa [Ic.mk_el,Finite.size,Ic.card_set]

theorem unbounded (u : Bound k b) (n : ℕ) (j : Ic M) (hj : j < k) :
    ∃ i : Ic M, j < i ∧ i < k ∧ PartialSC i (i.tower n) := by
  obtain ⟨t,f,h⟩ := u.enclose (T := k.set) (fun a z => k.on.1 _ a _ z)
    ((Ic.card_set _).trans_lt u.strict)
  have w := least_iff.mp ⟨b,u⟩
  have r : PartialSC k (k.tower n) := ⟨w.1,fun A _ _ v => w.2 _ (v.trans (k.tower_lt n).le)⟩
  have l := ((original f).layer ⟨k.set,h⟩ n).mpr ((degree_iff k w.1 n).mp r)
  have e := reflects t (Finite.layers n) ![k.set,k.set] (by
    intro i
    fin_cases i <;> exact h)
  have m : ∀ᶠ s in t.D, eval (fun x => x ε pi s.val t.Y)
      ![pi s.val k.set,pi s.val k.set] (Finite.layers n) := by
    refine e.mono fun s a => ?_
    have q : pi s.val ∘ (![k.set,k.set] : Fin 2 → M) =
        ![pi s.val k.set,pi s.val k.set] := by funext i; fin_cases i <;> rfl
    rw [← q]
    exact a.mpr l
  have := t.u.ne
  obtain ⟨s,a,d,⟨j',g⟩,e',v⟩ :=
    (m.and ((collapsed f).and (((f.tail h hj).and (f.segment h w.1.le)).and
      ((t.fine h).and (f.inacc h u.inacc))))).exists
  have z : (t.crit s).set ε pi s.val t.Y := by rw [g.2.1]; exact into e' h
  refine ⟨_,j',g.1,(degree_iff _ v.uncountable n).mpr ((d.layer ⟨_,z⟩ n).mp ?_)⟩
  change eval _ ![(t.crit s).set,(t.crit s).set] _ 
  rwa [g.2.1]

end
end Puente.Bounded.Slice
