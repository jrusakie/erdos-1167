import Fragmento.Finita

/-! A single ground action gives a full-extension measure on a
support that suffices both for descent and for the final Magidor step. -/
namespace Puente.Bounded
open Filter Prepare Prepare.Schedule OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {b k : Ic M} {t : Sky k}

theorem functions (f : t.Full) (x : all M A ε t.Y) (y : all M B ε t.Y) :
    all M (Fn M A B) ε t.Y := by
  refine f.subset (f.powers (f.pairs x y)) ?_
  intro z hz
  obtain ⟨F,rfl⟩ := of_mem_all hz
  refine mem_pow.mpr fun w hw => ?_
  obtain ⟨a,rfl⟩ := (mem_img (fn_code_df F)).mp hw
  exact mem_pairSpace (mem_all a) (mem_all (F a))

theorem pairs (f : t.Full) (x : all M A ε t.Y) (y : all M B ε t.Y) :
    all M (A × B) ε t.Y := by
  refine f.subset (f.pairs x y) fun z hz => ?_
  obtain ⟨⟨a,v⟩,rfl⟩ := of_mem_all hz
  exact mem_pairSpace (mem_all a) (mem_all v)

theorem tests {t : Sky c.k} (v : Base c t) (hx : all M A ε t.Y) :
    all M (c.Tests (Fn M A Prop)) ε t.Y := by
  have p := (v.full.bits v.upper c.high).mem
  have a : all M c.Cond ε t.Y := by
    refine v.full.subset v.poset fun z hz => ?_
    obtain ⟨q,rfl⟩ := of_mem_all hz
    exact c.mem.mpr q.property
  exact functions v.full (pairs v.full (functions v.full hx p) a) p

abbrev Test (c : Schedule M) := (topSize c).V
def Carried (U : GenericFilter c.Cond) [Fact (Gen M U)] (r : Ic M) :=
  NoFold U c.k ∧ ∃ D : Filter (Ck M U (Fn M r.V Prop)),
    Normal (target U c.k) D (fun y x => dn y (dn x) :
      Ck M U (Fn M r.V Prop) → Ck M U r.V → Prop)

variable {U : GenericFilter c.Cond} [Fact (Gen M U)]

theorem carry [Countable M] (u : Bound c.k b) :
    Carried U (topSize c) := by
  obtain ⟨t,v,hx⟩ := enclosure (c := c) u
  have e : all M (Test c) ε t.Y := by
    refine v.full.subset hx fun z hz => ?_
    obtain ⟨x,rfl⟩ := of_mem_all hz
    exact x.property
  have w : Ic.mk M (Fn M (Test c) Prop) ≤ c.k.tower ((c.depth+6)+1) := by
    rw [← Ic.exp_mk,Ic.mk_V,Ic.tower_succ]
    exact le_rfl
  have wt : Ic.mk M (c.Tests (Fn M (Test c) Prop)) ≤ c.k.tower (((c.depth+6)+1)+1) := by
    have j := Ic.tower_hi c.high.inf (c.depth+6+1)
    exact Ic.tower_fn c.high.inf (Ic.pair_le j w
      (c.cond_size.trans (c.k.tower_mono (Nat.le_succ _)))) (props.trans j)
  let r (s : t.S) (x : Test c) := (cd x : M) ε s.val
  have d : Df M (fun z : t.S × Test c => r z.1 z.2) := by unfold r; fun_prop
  let z : t.S → Fn M (Test c) Prop := fun s => ⟨r s,d.sec s⟩
  have dz : Df M z := Df.lam d _
  have g : Normal c.k t.D (fun s x => z s x) :=
    t.u.restrict (f := fun x : Test c => (⟨cd x,t.trans e (mem_all x)⟩ : El t.Y))
      (by fun_prop) fun _ _ he => cd_inj.mp (congrArg (fun x : El t.Y => x.val) he)
  obtain ⟨act⟩ := v.finiteAction (tests v e) wt dz
  have dt : Df M (fun s : Fn M (Test c) Prop × Test c => s.1 s.2) := by fun_prop
  have s : c.k ≤ Ic.mk M (Test c) := (top_ge c).trans_eq (Ic.mk_V _).symm
  exact ⟨fun _ _ _ l => act.preserve U c.high.inf s g (t := fun w x => w x) dt dz l,
    _,act.normal U c.high.inf s g (t := fun w x => w x) dt dz⟩

theorem Carried.high {r : Ic M} (h : Carried U r) (s : c.k ≤ r) : (target U c.k).Inacc := by
  obtain ⟨e,_,v⟩ := h
  have i : Ic.omega (Ext M U) < target U c.k := e.upper c.high.uncountable
  have l : target U c.k ≤ Ic.mk (Ext M U) (Ck M U r.V) := by
    apply lift_le
    rw [Ic.mk_V,Ic.mk_V]
    exact s
  apply Supports.inacc _ i
  exact v.supports.mono ((Ic.mk_V _).trans_le l)

end
end Puente.Bounded
