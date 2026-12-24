import Certificado.Torre

/-! The internal, possibly nonstandard, omega sequence of power sets.
At a fixed trace the bound is proved by internal induction, without an
external countable intersection of measure-one events. -/
namespace Puente
open Filter Trace Prepare
noncomputable section

variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M}

namespace Ic
variable (k)

theorem stackEx : ∃ f : Om M → M, Df M f ∧ f Om.zero = k.set ∧
    ∀ n, f (Om.succ n) = pow (f n) :=
  Om.rec_ex' k.set (F := fun _ x => pow x) (by fun_prop)

def stack := k.stackEx.choose
theorem stack_df : Df M k.stack := k.stackEx.choose_spec.1
@[fun_prop] theorem stack_app {x : A → Om M} (d : Df M x) :
    Df M (fun a => k.stack (x a)) := k.stack_df.comp d

theorem stack_zero : k.stack Om.zero = k.set := k.stackEx.choose_spec.2.1
theorem stack_succ (n : Om M) : k.stack (Om.succ n) = pow (k.stack n) :=
  k.stackEx.choose_spec.2.2 n

def heap := (iUnion_ex k.stack_df).choose

theorem heap_mem (x : M) : x ε k.heap ↔ ∃ n, x ε k.stack n :=
  (iUnion_ex k.stack_df).choose_spec x

theorem stack_sub (n : Om M) : incl (k.stack n) k.heap :=
  fun x e => (k.heap_mem x).mpr ⟨n,e⟩

def beth := card k.heap

def stage (n : Om M) := card (k.stack n)
@[fun_prop] theorem stage_df {x : A → Om M} (d : Df M x) :
    Df M (fun a => k.stage (x a)) := (k.stack_app d).icCard

theorem stage_zero : k.stage Om.zero = k := by rw [stage,stack_zero,card_set]
theorem stage_succ (n : Om M) : k.stage (Om.succ n) = (k.stage n).exp := by
  rw [stage,stack_succ,← exp_eq]; rfl

theorem stage_le (n : Om M) : k.stage n ≤ k.beth := (k.stack_sub _).card
theorem stage_lt (n : Om M) : k.stage n < k.beth :=
  (lt_exp _).trans_le ((stage_succ _ _).symm.trans_le (k.stage_le _))

theorem lt_beth : k < k.beth := k.stage_zero.symm.trans_lt (k.stage_lt _)

theorem tower_stage (n : ℕ) : ∃ i : Om M, k.tower n = k.stage i := by
  induction n with
  | zero => exact ⟨_,(tower_zero k).trans k.stage_zero.symm⟩
  | succ n ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨Om.succ i,by rw [tower_succ,e,stage_succ]⟩

theorem tower_lt (n : ℕ) : k.tower n < k.beth := by
  obtain ⟨i,e⟩ := k.tower_stage n
  exact e.trans_lt (k.stage_lt i)

theorem beth_le {l : Ic M} (hi : omega M ≤ l) (h : ∀ i, k.stage i ≤ l) : k.beth ≤ l :=
  covered hi (p := fun _ : Om M => True) (by fun_prop) k.stack_df
    (num_all.trans_le ((mk_el _).trans_le hi))
    (fun n _ => h n) fun x e => by
      obtain ⟨n,v⟩ := (k.heap_mem x).mp e
      exact ⟨n,trivial,v⟩

end Ic

theorem Trace.pow_sub (s x : M) : incl (pi s (pow x)) (pow (pi s x)) := by
  intro y h
  obtain ⟨z,hz,_,rfl⟩ := Trace.mem.mp h
  refine mem_pow.mpr fun w hw => ?_
  obtain ⟨v,hv,m,rfl⟩ := Trace.mem.mp hw
  exact into m (mem_pow.mp hz _ hv)

namespace Sky
variable {t : Sky k} {i : Ic M} {s : t.S}

theorem stack_lt (h : i.Inacc) (l : t.crit s < i) (n : Om M) :
    Ic.card (pi s.val (k.stack n)) < i := by
  refine Om.ind (p := fun n => Ic.card (pi s.val (k.stack n)) < i) (by fun_prop)
    (by rw [Ic.stack_zero]; exact l) ?_ n
  intro m e
  rw [Ic.stack_succ]
  exact (Trace.pow_sub _ _).card.trans_lt (h.pow_lt e)

theorem heap_lt (h : i.Inacc) (l : t.crit s < i) : Ic.card (pi s.val k.heap) < i := by
  refine Ic.covered_lt h (p := fun _ : Om M => True) (by fun_prop)
    (f := fun n => pi s.val (k.stack n)) (by fun_prop)
    (num_all.trans_lt ((Ic.mk_el _).trans_lt h.uncountable))
    (fun n _ => stack_lt h l n) ?_
  intro x hx
  obtain ⟨y,hy,m,rfl⟩ := Trace.mem.mp hx
  obtain ⟨n,e⟩ := (k.heap_mem y).mp hy
  exact ⟨n,trivial,into m e⟩

theorem coords_heap_lt (h : i.Inacc) (l : t.crit s < i) (n : ℕ) :
    Ic.card (pi s.val (Prepare.coords n k.heap)) < i := by
  induction n with
  | zero => exact heap_lt h l
  | succ n ih =>
    simp only [Prepare.coords,Function.iterate_succ_apply']
    exact (Trace.pow_sub _ _).card.trans_lt (h.pow_lt ih)

theorem Full.heap_count (f : t.Full) (a : k.heap ε t.Y) {x : M} (hx : x ε t.Y) {n : ℕ}
    (m : Ic.card x ≤ k.beth.tower n) :
    ∀ᶠ s in t.D, ∀ i : Ic M, i.Inacc → t.crit s < i →
      Ic.card (pick x (fun y => y ε s.val)) < i := by
  have b : Ic.card x ≤ Ic.card (Prepare.coords n k.heap) := by
    suffices w : Ic.card (Prepare.coords n k.heap) = k.beth.tower n by exact m.trans_eq w.symm
    clear m
    induction n with
    | zero => rw [Ic.tower_zero]; rfl
    | succ n ih =>
      simp only [Prepare.coords,Function.iterate_succ_apply',← Ic.exp_eq,Ic.tower_succ]
      exact congrArg Ic.exp ih
  filter_upwards [Sky.count hx,f.le hx (f.coords a n)] with s h g i r l
  exact (h.trans (g.mpr b)).trans_lt (coords_heap_lt r l n)

end Sky
end
end Puente
