import Certificado.TrazaLocal

/-! Reflection from the singular strong limit and its successor. -/
namespace Puente
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k l : Ic M} {x y : M}

theorem Ic.subset (e : k ≤ l) : incl k.set l.set := by
  rcases e.eq_or_lt with rfl|e
  · exact incl.refl _
  · exact fun _ h => l.on.1 _ (Ic.lt_def.mp e) _ h

theorem Trace.incl_pi (s : M) (l : incl x y) : incl (pi s x) (pi s y) := by
  intro a ha
  obtain ⟨b,hb,h,rfl⟩ := Trace.mem.mp ha
  exact into h (l _ hb)

theorem trans_pow (r : ∀ a, a ε x → incl a x) {a : M} (h : a ε pow x) : incl a (pow x) :=
  fun _ m => mem_pow.mpr (r _ (mem_pow.mp h _ m))

theorem sky_bounded (e : Supports k (El (pow (pow l.set)))) :
    ∃ t : Sky k, ∀ b : Ic M, b ≤ l → b.set ε t.Y ∧ pow b.set ε t.Y := by
  obtain ⟨D,g⟩ := e.measure
  have v : ∀ a, a ε l.set → incl a l.set := fun a ha => l.on.1 _ ha
  let t : Sky k := ⟨pow (pow l.set),fun {_ _} a b => trans_pow
    (fun _ m => trans_pow v m) a _ b,D,g⟩
  refine ⟨t,fun b hb => ⟨?_,?_⟩⟩
  · exact mem_pow.mpr fun _ m => mem_pow.mpr (v _ (Ic.subset hb _ m))
  · exact mem_pow.mpr (Ic.subset hb).pow

namespace Sky
variable {t : Sky k}

theorem succ_bound (h : l.set ε t.Y) :
    ∀ᶠ s in t.D, Ic.card (pi s.val l.succ.set) ≤ (Ic.card (pi s.val l.set)).succ := by
  have a : ∀ᶠ s in t.D, ∀ y, y ε pi s.val l.succ.set →
      Ic.card y ≤ Ic.card (pi s.val l.set) := by
    refine t.each (by fun_prop) fun y hy => carries h ?_
    rw [Ic.card_set,← Ic.lt_succ_iff]
    exact (Ic.mem_iff (l.succ.on.mem hy) _).mp hy
  filter_upwards [a] with s g
  let p : Od M := ⟨_,Trace.on l.succ.on s.val⟩
  let j := Ic.card (pi s.val l.set)
  have e : (Ic.card p.val).val ≤ p := Ic.least (Emb.of_subset (incl.refl _))
  apply le_of_not_gt
  intro w
  have m : j.succ.set ε p.val := (show j.succ.val < (Ic.card p.val).val from w).trans_le e
  exact (Ic.lt_succ j).not_ge ((Ic.card_set _).symm.trans_le (g _ m))

theorem stage_cover (hi : Ic.omega M ≤ k) (s : M) :
    ∀ x, x ε pi s k.beth.set → ∃ n, x ε pi s (k.stage n).set := by
  intro x hx
  obtain ⟨y,hy,r,rfl⟩ := Trace.mem.mp hx
  have on := k.beth.on.mem hy
  obtain ⟨n,l⟩ := Ic.below_beth hi ((Ic.mem_iff on _).mp hy)
  exact ⟨n,into r ((Ic.mem_iff on _).mpr l)⟩

theorem stage_strict (hi : Ic.omega M ≤ k) {s : M} {b : Ic M}
    (l : b < Ic.card (pi s k.beth.set)) (w : Ic.omega M ≤ Ic.card (pi s (k.stage Om.zero).set)) :
    ∃ n, b < Ic.card (pi s (k.stage n).set) := by
  by_contra! h
  exact l.not_ge (Ic.covered (w.trans (h _)) (p := fun _ : Om M => True) (by fun_prop)
    (f := fun n => pi s (k.stage n).set) (by fun_prop)
    (num_all.trans_le ((Ic.mk_el _).trans_le (w.trans (h _)))) (fun n _ => h n)
    (fun x hx => (stage_cover hi s x hx).imp fun _ m => ⟨trivial,m⟩))

end Sky
end
end Puente
