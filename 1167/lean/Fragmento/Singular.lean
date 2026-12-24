import Fragmento.Sucesiones

/-! A trace support with no unnecessary second power set. Keep
P(b) as an individual element for each b ⊆ θ, the ordinal θ⁺ and
its elements. All four pieces together still have size at most 2^θ. -/
namespace Puente.Bounded
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k l : Ic M}

def traceSet (l : Ic M) : M :=
  un (un (pow l.set) (send (pow l.set) pow))
    (un l.succ.set (send (pow l.set) (fun _ => l.succ.set)))

theorem traceSize (i : Ic.omega M ≤ l) : Ic.card (traceSet l) ≤ l.exp := by
  have h := i.trans (Ic.lt_exp l).le
  exact Ic.card_un h (Ic.card_un h le_rfl (Ic.card_send (by fun_prop)))
    (Ic.card_un h ((Ic.card_set _).trans_le (Ic.succ_le.mpr (Ic.lt_exp _)))
      (Ic.card_send (by fun_prop)))

theorem traceTrans (l : Ic M) : TransSet (traceSet l) := by
  intro x y hx hy
  rcases mem_un.mp hx with e|e
  · apply (incl.left _ _)
    apply (incl.left _ _)
    rcases mem_un.mp e with w|w
    · exact trans_pow (fun _ m => l.on.1 _ m) w _ hy
    · obtain ⟨b,hb,rfl⟩ := (mem_send (by fun_prop : Df M (pow : M → M))).mp w
      exact (show incl b l.set from mem_pow.mp hb).pow y hy
  · apply (incl.right _ _)
    apply (incl.left _ _)
    rcases mem_un.mp e with w|w
    · exact l.succ.on.1 _ w _ hy
    · obtain ⟨_,_,rfl⟩ := (mem_send (by fun_prop : Df M (fun _ : M => l.succ.set))).mp w
      exact hy

theorem traceSky (a : k.Inacc) (s : Supports k k.beth.V) :
    ∃ t : Sky k, k.beth.succ.set ε t.Y ∧
      ∀ b : Ic M, b ≤ k.beth → b.set ε t.Y ∧ pow b.set ε t.Y := by
  obtain ⟨D,g⟩ := ((expandBeth a s).2 (El (traceSet k.beth))
    ((Ic.mk_el _).trans_le (traceSize (a.inf.trans k.lt_beth.le)))).measure
  let t : Sky k := ⟨_,fun {_ _} x y => traceTrans k.beth x y,D,g⟩
  refine ⟨t,mem_un.mpr (.inr (mem_un.mpr (.inr ?_))),fun b hb => ?_⟩
  · exact (mem_send (by fun_prop)).mpr ⟨_,mem_pow.mpr (incl.refl _),rfl⟩
  · have x := mem_pow.mpr (Ic.subset hb)
    exact ⟨mem_un.mpr (.inl (mem_un.mpr (.inl x))),
      mem_un.mpr (.inl (mem_un.mpr (.inr ((mem_send (by fun_prop)).mpr ⟨_,x,rfl⟩))))⟩

namespace Reflection
open Sky
theorem witness (a : k.Inacc) (s : Supports k k.beth.V) : ∃ μ, Witness k μ := by
  obtain ⟨t,vv,e⟩ := traceSky a s
  have sch := localSch a s
  let θ := k.beth
  have h := (e θ le_rfl).1
  have b := (e k k.lt_beth.le).1
  have sm := a.limit _ (a.limit _ a.uncountable)
  have w : ∀ᶠ s in t.D, (Ic.omega M).exp < Ic.card (pi s.val (k.stage Om.zero).set) := by
    rw [Ic.stage_zero]
    have z := fixed_ord (Ic.lt_def.mp sm) b
    have r := carries (x := (Ic.omega M).exp.exp.set) b (by simpa only [Ic.card_set] using sm.le)
    filter_upwards [z,r] with s h1 h2
    rw [h1,Ic.card_set] at h2
    exact (Ic.lt_exp _).trans_le h2
  have g : ∀ᶠ s in t.D, ∀ n : Om M,
      (Ic.card (pi s.val (k.stage n).set)).exp ≤ Ic.card (pi s.val (k.stage (Om.succ n)).set) := by
    refine t.u.meet (I := Om M) ((Ic.mk_el _).trans_lt a.uncountable) _ (by fun_prop) fun n => ?_
    exact carries_pow (e _ (k.stage_le n)).2 (e _ (k.stage_le _)).1
      (by rw [Ic.card_set,Ic.card_set,Ic.stage_succ])
  have u := carries_pow (e _ le_rfl).2 vv
    (by rw [Ic.card_set,Ic.card_set]; exact sch.le)
  obtain ⟨s,r,f,j,v,q⟩ := (w.and (g.and (u.and ((succ_bound h).and (t.shrink θ.set))))).exists
  let m := Ic.card (pi s.val θ.set)
  let d (n : Om M) := Ic.card (pi s.val (k.stage n).set)
  have dd : Df M d := by unfold d; fun_prop
  have below (n) : d n ≤ m := (Trace.incl_pi _ (Ic.subset (k.stage_le n))).card
  have ls (n) : d n < m := (Ic.lt_exp _).trans_le ((f n).trans (below _))
  have large := r.trans_le (below Om.zero)
  have h0 := ((Ic.lt_exp _).trans r).le
  have unb (i : Ic M) (l : i < m) : ∃ n, i < d n := stage_strict a.inf l h0
  refine ⟨m,large,q,Ic.cf_of_seq ((Ic.lt_exp _).trans large) dd ls unb,?_,
    le_antisymm (j.trans v) (Ic.succ_le.mpr (Ic.lt_exp _))⟩
  intro i hi
  obtain ⟨n,t⟩ := unb i hi
  exact (Ic.exp_mono t.le).trans_lt ((f n).trans_lt (ls _))

end Reflection
end
end Puente.Bounded
