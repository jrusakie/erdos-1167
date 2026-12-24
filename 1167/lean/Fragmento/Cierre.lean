import Certificado.Negativa

/-! A bounded replacement for the unrestricted supply of measures.
All limits, sizes, iterations indexed by omega and filter assertions
are internal to any model of the object axioms. -/
namespace Puente.Bounded
open Filter
noncomputable section
variable {M : Type} [SetModel M] {k a b : Ic M} {x y : M}

def StrongLimit (b : Ic M) := ∀ j, j < b → j.exp < b
def TransSet (x : M) := ∀ {y z}, y ε x → z ε y → z ε x

/-- Only use measures on spaces at or below b. -/
structure Bound (k b : Ic M) : Prop where
  uncountable : Ic.omega M < k
  strict : k < b
  limit : StrongLimit b
  measure : ∀ X : M, Ic.card X ≤ b →
    ∃ D : Filter (El (pow X)), Normal k D Extract.elts

theorem Bound.inacc (u : Bound k b) : k.Inacc := by
  obtain ⟨D,s⟩ := u.measure k.set (by rw [Ic.card_set]; exact u.strict.le)
  have sup := s.supports
  apply Supports.inacc _ u.uncountable
  exact sup.mono (by rw [Ic.mk_V,Ic.mk_el,Ic.card_set])

theorem StrongLimit.pow (h : StrongLimit b) (hx : Ic.card x < b) :
    Ic.card (Puente.pow x) < b := (Ic.exp_eq x).symm.trans_lt (h _ hx)

theorem StrongLimit.tower (h : StrongLimit b) (lo : a < b) (n : ℕ) :
    a.tower n < b := by
  induction n with
  | zero => simpa only [Ic.tower_zero] using lo
  | succ n ih =>
    rw [Ic.tower_succ]
    exact h _ ih

theorem StrongLimit.beth (h : StrongLimit b) (hi : Ic.omega M ≤ b) (lo : a < b) :
    a.beth ≤ b := by
  apply Ic.beth_le _ hi
  suffices g : ∀ i, a.stage i < b from fun i => (g i).le
  refine Om.ind (p := fun i => a.stage i < b) (by fun_prop) ?_ ?_
  · rw [Ic.stage_zero]; exact lo
  · intro i ih
    rw [Ic.stage_succ]
    exact h _ ih

/-- Internal closure under finite powers. The result is a union of
omega many sets of size strictly below b, so its size is at most b. -/
theorem Bound.enclose (u : Bound k b) {T : M} (tr : TransSet T) (lt : Ic.card T < b) :
    ∃ t : Sky k, t.Full ∧ T ε t.Y := by
  obtain ⟨g,dg,h0,hs⟩ := Om.rec_ex' (M := M) T (F := fun _ y => pow y) (by fun_prop)
  have small : ∀ n : Om M, Ic.card (g n) < b := by
    refine Om.ind (p := fun n => Ic.card (g n) < b) (by fun_prop) ?_ ?_
    · rwa [h0]
    · intro n ih
      rw [hs]
      exact u.limit.pow ih
  have st : ∀ n : Om M, incl (g n) (g (Om.succ n)) := by
    refine Om.ind (p := fun n => incl (g n) (g (Om.succ n))) (by fun_prop) ?_ ?_
    · rw [hs,h0]
      exact fun _ e => mem_pow.mpr (fun _ hz => tr e hz)
    · intro n ih
      rw [hs (Om.succ n)]
      conv => lhs; rw [hs]
      exact ih.pow
  have base : ∀ n : Om M, incl T (g n) :=
    Om.ind (p := fun n => incl T (g n)) (by fun_prop)
      (by rw [h0]; exact incl.refl _) (fun n ih => ih.trans (st n))
  have both : ∀ n m, ∃ l, incl (g n) (g l) ∧ incl (g m) (g l) := by
    refine Om.ind (p := fun n => ∀ m, ∃ l, incl (g n) (g l) ∧ incl (g m) (g l))
      (by fun_prop) (fun m => ⟨m,by rw [h0]; exact base m,incl.refl _⟩) ?_
    intro n ih m
    obtain ⟨l,e,f⟩ := ih m
    exact ⟨Om.succ l,by rw [hs,hs]; exact e.pow,f.trans (st l)⟩
  obtain ⟨Y,hy⟩ := iUnion_ex dg
  have hi := u.uncountable.le.trans u.strict.le
  have hY : Ic.card Y ≤ b := Ic.covered hi (p := fun _ : Om M => True)
    (by fun_prop) dg (num_all.trans_le ((Ic.mk_el _).trans_le hi))
    (fun n _ => (small n).le) fun x e => by
      obtain ⟨n,v⟩ := (hy x).mp e
      exact ⟨n,trivial,v⟩
  have ty : ∀ {x y}, x ε Y → y ε x → y ε Y := by
    intro x y hx ey
    obtain ⟨n,hn⟩ := (hy x).mp hx
    have e := st n x hn
    rw [hs] at e
    exact (hy y).mpr ⟨n,mem_pow.mp e _ ey⟩
  obtain ⟨D,hd⟩ := u.measure Y hY
  let t : Sky k := ⟨Y,ty,D,hd⟩
  have ht : T ε Y := (hy _).mpr ⟨Om.succ Om.zero,by
    rw [hs,h0]; exact mem_pow.mpr (incl.refl _)⟩
  refine ⟨t,⟨?_,?_,?_⟩,ht⟩
  · intro x y hx he
    obtain ⟨n,hn⟩ := (hy x).mp hx
    obtain ⟨m,hm⟩ := (hy y).mp he
    obtain ⟨l,e,f⟩ := both n m
    refine (hy _).mpr ⟨Om.succ l,?_⟩
    rw [hs,mem_pow]
    intro a ha
    rcases mem_upair.mp ha with rfl|rfl
    · exact e _ hn
    · exact f _ hm
  · intro x y hx he
    obtain ⟨n,hn⟩ := (hy x).mp hx
    obtain ⟨m,hm⟩ := (hy y).mp he
    obtain ⟨l,e,f⟩ := both n m
    have a := st l _ (e _ hn)
    have v := st l _ (f _ hm)
    rw [hs,mem_pow] at a v
    refine (hy _).mpr ⟨Om.succ l,?_⟩
    rw [hs,mem_pow]
    exact fun z hz => (mem_un.mp hz).elim (a z) (v z)
  · intro x hx
    obtain ⟨n,hn⟩ := (hy x).mp hx
    have l := st n x hn
    rw [hs] at l
    refine (hy _).mpr ⟨Om.succ (Om.succ n),?_⟩
    rw [hs,hs,mem_pow]
    exact (show incl x (g n) from mem_pow.mp l).pow

end
end Puente.Bounded
