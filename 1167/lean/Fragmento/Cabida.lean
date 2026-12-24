import Fragmento.Trazas
import Fragmento.Etapas
import Fragmento.Alfabeto

/-! All tests for the terminal action fit. The power bound is fixed
in the ground model, independently of any later generic filter. -/
namespace Puente.Bounded.Finite
open Filter Prepare Prepare.Schedule OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {k : Ic M} {t : Sky k} {r : ℕ}

theorem fun_member (g : t.Room r) (x : all M A ε t.Y) (y : all M B ε t.Y)
    (F : Fn M A B) : (cd F : M) ε t.Y := by
  refine g.H.close g.inf ?_ (le_trans ?_ (g.H.size x))
  · intro w hw
    obtain ⟨a,rfl⟩ := (mem_img (fn_code_df F)).mp hw
    exact g.pr (t.trans x (mem_all _)) (t.trans y (mem_all _))
  · change Ic.card (cd F : M) ≤ Ic.mk M A
    rw [← Ic.mk_el,Ic.mk_le]
    refine Emb.of_surj (g := fun a : A => (⟨cd (a,F a),
      (mem_img (fn_code_df F)).mpr ⟨a,rfl⟩⟩ : El (cd F : M))) (by fun_prop) fun u => ?_
    obtain ⟨a,h⟩ := (mem_img (fn_code_df F)).mp u.property
    exact ⟨a,Subtype.ext h.symm⟩

theorem pairs (g : t.Room r) (x : all M A ε t.Y) (y : all M B ε t.Y) :
    all M (A × B) ε t.Y := by
  refine g.H.close g.inf ?_ (Ic.pair_le g.inf (g.H.size x) (g.H.size y))
  intro z hz
  obtain ⟨⟨a,b⟩,rfl⟩ := of_mem_all hz
  exact g.pr (t.trans x (mem_all _)) (t.trans y (mem_all _))

theorem tests {t : Sky c.k} (v : Short c t) (hx : all M A ε t.Y)
    (w : Ic.mk M (Tiny c.k A) ≤ c.k.tower c.depth) :
    incl (all M (c.Tests (Tiny c.k A))) t.Y := by
  have p := (v.full.bits v.upper c.high).mem
  have a : all M c.Cond ε t.Y := by
    refine v.full.subset v.poset fun z hz => ?_
    obtain ⟨q,rfl⟩ := of_mem_all hz
    exact c.mem.mpr q.property
  have b : all M (Tiny c.k A) ε t.Y := by
    refine v.full.H.close v.full.inf ?_ w
    intro z hz
    obtain ⟨q,rfl⟩ := of_mem_all hz
    exact fun_member v.full hx p q.val
  intro z hz
  obtain ⟨q,rfl⟩ := of_mem_all hz
  exact fun_member v.full (pairs v.full b a) p q

abbrev Size (c : Schedule M) := c.k.tower c.depth

theorem room (i : 1 ≤ c.depth) (u : PartialSC c.k (c.k.tower (c.depth+1))) :
    ∃ t : Sky c.k, Short c t ∧ (Size c).set ε t.Y := by
  obtain ⟨t,g⟩ := Sky.Room.make u
  exact ⟨t,⟨g,i⟩,g.ordinal le_rfl⟩

variable {U : GenericFilter c.Cond} [Fact (Gen M U)]

theorem carry [Countable M] (i : 1 ≤ c.depth) (u : PartialSC c.k (c.k.tower (c.depth+1))) :
    Carried U (Size c) := by
  obtain ⟨t,v,hx⟩ := room (c := c) i u
  have e : all M (Size c).V ε t.Y := by
    refine v.full.subset hx fun z hz => ?_
    obtain ⟨x,rfl⟩ := of_mem_all hz
    exact x.property
  have w : Ic.mk M (Tiny c.k (Size c).V) ≤ c.k.tower c.depth :=
    tinySize c.high.inf i (Ic.mk_V _).le
  have wt : Ic.mk M (c.Tests (Tiny c.k (Size c).V)) ≤ c.k.tower (c.depth+1) := by
    have j := Ic.tower_hi c.high.inf c.depth
    exact Ic.tower_fn c.high.inf (Ic.pair_le j w (conditions c i)) (props.trans j)
  let r (s : t.S) (x : (Size c).V) := (cd x : M) ε s.val
  have d : Df M (fun z : t.S × (Size c).V => r z.1 z.2) := by unfold r; fun_prop
  let z : t.S → Fn M (Size c).V Prop := fun s => ⟨r s,d.sec s⟩
  have dz : Df M z := Df.lam d _
  have g : Normal c.k t.D (fun s x => z s x) :=
    t.u.restrict (f := fun x : (Size c).V => (⟨cd x,t.trans e (mem_all x)⟩ : El t.Y))
      (by fun_prop) fun _ _ he => cd_inj.mp (congrArg (fun x : El t.Y => x.val) he)
  obtain ⟨u,du,hu⟩ := restrictTrace (c := c) (t := t) dz
  obtain ⟨a⟩ := v.finiteAction (tests v e w) le_rfl wt du
  obtain ⟨act⟩ := enlarge (c := c) (t := t) hu g a
  have dt : Df M (fun s : Fn M (Size c).V Prop × (Size c).V => s.1 s.2) := by fun_prop
  have s : c.k ≤ Ic.mk M (Size c).V := (c.k.tower_ge _).trans_eq (Ic.mk_V _).symm
  exact ⟨fun _ _ _ l => act.preserve U c.high.inf s g (t := fun w x => w x) dt dz l,
    _,act.normal U c.high.inf s g (t := fun w x => w x) dt dz⟩


end
end Puente.Bounded.Finite
