import Fragmento.Cota
import Fragmento.Hileras

/-!
Preservation for a forcing of size smaller than the critical
cardinal. The action is the identity. Uniform decisions follow
from constancy modulo a complete ultrafilter. No ground measure
is asserted to be an ultrafilter on all new subsets.
-/
namespace Puente.Bounded
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A P : Type} [SetModel M] [Cod M A] [Small M A] {k : Ic M}
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {D : Filter A}

theorem trivialAction (a : Ultra k D) (l : Ic.mk M P < k) :
    Nonempty (Action M D (fun s => s) P) := by
  have sim (p : P) : Sim p p := fun r h => ⟨r,le_rfl,h⟩
  refine ⟨⟨fun _ p => p,by fun_prop,fun _ _ g => Eventually.of_forall fun _ => g,
    fun p => Eventually.of_forall fun _ => sim p,?_⟩⟩
  intro R d h p
  obtain ⟨f,df,hf⟩ := choice (M := M) (R := fun s q => q ≤ p ∧ R s q)
    (by fun_prop) (fun s => h s p)
  obtain ⟨q,hq⟩ := a.const l df
  have := a.ne
  obtain ⟨s,e⟩ := hq.exists
  exact ⟨q,by rw [← e]; exact (hf s).1,hq.mono fun t g =>
    ⟨q,g ▸ (hf t).2,sim q⟩⟩

theorem small_preserves [Countable M] {n : ℕ} (u : PartialSC k (k.tower n))
    (l : Ic.mk M P < k) (G : GenericFilter P) [Fact (Gen M G)] :
    NoFold G k ∧ PartialSC (target G k) ((target G k).tower n) := by
  obtain ⟨U,h⟩ := u.2 (k.tower n).V (Ic.mk_V _).le
  obtain ⟨act⟩ := trivialAction h.toUltra l
  have s : k ≤ Ic.mk M (k.tower n).V := (k.tower_ge _).trans_eq (Ic.mk_V _).symm
  have dt : Df M (fun x : Fn M (k.tower n).V Prop × (k.tower n).V => x.1 x.2) := by fun_prop
  have nf : NoFold G k :=
    fun _ _ _ a => act.preserve G u.1.le s h (t := fun z b => z b) dt Df.id a
  have v := act.normal G u.1.le s h (t := fun z b => z b) dt Df.id
  have m : (target G k).tower n ≤ Ic.mk (Ext M G) (Ck M G (k.tower n).V) := by
    have e := tower_up G k u.1.le (n := 0) (by rw [Ic.tower_zero]; exact l.le) n
    rw [Nat.zero_add] at e
    exact e
  exact ⟨nf,nf.upper u.1,fun _ _ _ a => v.supports.mono (a.trans m)⟩

namespace Collapse
variable {μ : Ic M}

theorem small (a : k.Inacc) (i : Ic.omega M ≤ μ) (e : μ < k) :
    Ic.mk M (Matrix μ) < k := by
  have l := Ic.succ_le.mpr (Ic.lt_exp μ)
  have w := i.trans (Ic.lt_succ _).le
  have p := Ic.pair_le w (Ic.mk_V μ.succ).le ((Ic.mk_V μ).trans_le (Ic.lt_succ _).le)
  exact (Cohen.bound w p).trans_lt (a.limit _ (l.trans_lt (a.limit _ e)))

theorem witness [Countable M] (l : μ < k) (m : (Ic.omega M).exp < μ)
    (cf : μ.cf = Ic.omega M) (lim : StrongLimit μ) (G : GenericFilter (Matrix μ))
    [Fact (Gen M G)] (nf : NoFold G k) : Witness (target G k) (target G μ) := by
  have i := (Ic.lt_exp _).trans m
  have h := (closed G i.le).retains
  refine ⟨?_,nf _ ((Ic.mk_V _).trans_lt l),h.cofinality i cf,h.limit i.le lim,sch G i.le⟩
  rw [← om_eq G]
  exact (h.power ((Ic.mk_el _).trans_le i.le)).trans_lt (h.nf _ (by
    rw [← Ic.exp_mk,Ic.mk_el]; exact m))

theorem singular (a : k.Inacc) :
    ∃ μ : Ic M, μ < k ∧ (Ic.omega M).exp < μ ∧ μ.cf = Ic.omega M ∧ StrongLimit μ := by
  let μ := (Ic.omega M).beth
  have b : μ < k := by
    have u : μ ≤ k := StrongLimit.beth a.limit a.inf a.uncountable
    refine lt_of_le_of_ne u fun e => ?_
    have co : μ.cf = Ic.omega M := Ic.beth_cf le_rfl
    rw [e,a.eq] at co
    exact a.uncountable.ne co.symm
  have p : (Ic.omega M).exp < μ := by
    have e := (Ic.omega M).tower_lt 1
    rwa [Ic.tower_succ _ 0,Ic.tower_zero] at e
  exact ⟨_,b,p,Ic.beth_cf le_rfl,Ic.beth_limit le_rfl⟩

end Collapse
end
end Puente.Bounded
