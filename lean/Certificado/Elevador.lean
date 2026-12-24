import Certificado.Compresion
import Certificado.Valores

/-!
The precise action on arbitrary dense relations needed to extend a
measure to the generic extension. The relation is indexed by the
*fixed* support Z. Its power set of tests is selected in advance.
-/
namespace Puente
open Filter Trace
noncomputable section

def Sim {P : Type} [Preorder P] (p q : P) := ∀ r, r ≤ p → ∃ u, u ≤ r ∧ u ≤ q

variable {M A P Z : Type} [SetModel M] [Cod M A] [Cod M P] [Small M P] [Preorder P]
  [DfOrder M P] [Cod M Z]

@[fun_prop] theorem Df.sim {p q : A → P} (dp : Df M p) (dq : Df M q) :
    Df M (fun a => Sim (p a) (q a)) := by unfold Sim; fun_prop

structure Action (M : Type) [SetModel M] {A Z : Type} [Cod M A] [Cod M Z]
    (D : Filter A) (z : A → Z) (P : Type) [Cod M P] [Small M P] [Preorder P] [DfOrder M P] where
  go : A → P → P
  df : Df M (fun a : A × P => go a.1 a.2)
  mono : ∀ p q, q ≤ p → ∀ᶠ s in D, go s q ≤ go s p
  master : ∀ p, ∀ᶠ s in D, Sim (go s p) p
  decide : ∀ R : Z → P → Prop, Df M (fun x : Z × P => R x.1 x.2) →
    (∀ y p, ∃ q, q ≤ p ∧ R y q) → ∀ p, ∃ q, q ≤ p ∧
      ∀ᶠ s in D, ∃ r, R (z s) r ∧ Sim (go s q) r

namespace Prepare.Schedule
variable {c : Schedule M} {t : Sky c.k}

@[ext] structure Cond (c : Schedule M) where
  val : M
  property : c.Valid val

instance : Cod M c.Cond := via M (fun p : c.Cond => (⟨p.val,c.mem.mpr p.property⟩ : El c.poset))
  ⟨fun _ _ h => Cond.ext (congrArg (fun z : El c.poset => z.val) h),
    fun p => ⟨⟨p.val,c.mem.mp p.property⟩,rfl⟩⟩

instance : Small M c.Cond := Small.of_mem c.poset fun p => c.mem.mpr p.property
instance : Inhabited c.Cond := ⟨⟨emp,c.vacant⟩⟩

instance : PartialOrder c.Cond where
  le p q := incl q.val p.val
  le_refl _ := incl.refl _
  le_trans _ _ _ a b := b.trans a
  le_antisymm _ _ a b := Cond.ext (b.antisymm a)

@[fun_prop] theorem cond_df {x : A → c.Cond} (d : Df M x) : Df M (fun a => (x a).val) := d
@[fun_prop] theorem cond_mk {x : A → M} (d : Df M x) (h : ∀ a, c.Valid (x a)) :
    Df M (fun a => (⟨x a,h a⟩ : c.Cond)) := d

instance : DfOrder M c.Cond where
  le' := by change Df M (fun z : c.Cond × c.Cond => incl z.2.val z.1.val); fun_prop

theorem cond_size (c : Schedule M) : Ic.mk M c.Cond ≤ c.k.tower (c.depth+6) := by
  refine le_trans (b := Ic.mk M (El c.poset)) (Ic.mk_le.mpr ?_)
    ((Ic.mk_el _).trans_le c.poset_size)
  exact ⟨fun p => ⟨p.val,c.mem.mpr p.property⟩,by fun_prop,fun _ _ h => Cond.ext
    (congrArg (fun a : El c.poset => a.val) h)⟩

open Classical in
def pack (c : Schedule M) (x : M) : c.Cond := if h : c.Valid x then ⟨x,h⟩ else default

theorem pack_ok {x : M} (e : c.Valid x) : (c.pack x).val = x := by simp [pack,e]

@[fun_prop] theorem pack_df {x : A → M} (dx : Df M x) : Df M (fun a => c.pack (x a)) := by
  classical
  have d : Df M (fun a => if c.Valid (x a) then x a else (emp : M)) := by fun_prop
  suffices hh : Df M (fun a => (c.pack (x a)).val) from hh
  exact d.congr fun a => by unfold pack; split <;> rfl

theorem sim_of {p q : c.Cond} (h : c.Mimics p.val q.val) : Sim p q := by
  intro r l
  exact ⟨⟨_,(h.mono l).union r.property q.property⟩,incl.left _ _,incl.right _ _⟩

abbrev Tests (c : Schedule M) (Z : Type) [Cod M Z] := Fn M (Z × c.Cond) Prop

theorem tests_size [Small M Z] {n : ℕ} (e : Ic.mk M Z ≤ c.k.beth.tower n) :
    Ic.mk M (c.Tests Z) ≤ c.k.beth.tower (n+1) := by
  have w := c.high.inf.trans c.k.lt_beth.le
  have hi := Ic.tower_hi w n
  exact Ic.tower_fn w (Ic.pair_le hi e
    (c.cond_size.trans ((c.k.tower_lt _).le.trans (c.k.beth.tower_ge n)))) (props.trans hi)

def test (z : t.S → Z) (b : c.Tests Z) (s : t.S) (r : M) : Prop :=
  (∀ p : c.Cond, ∃ q, q ≤ p ∧ b (z s,q)) → b (z s,c.pack r)

theorem test_df [Small M Z] {z : t.S → Z} (dz : Df M z) :
    Df M (fun x : c.Tests Z × t.S × M => test (t := t) z x.1 x.2.1 x.2.2) := by
  unfold test
  fun_prop

theorem test_dense (z : t.S → Z) (b : c.Tests Z) (s : t.S) (r : M) (hr : c.Valid r) :
    ∃ q, c.Valid q ∧ incl r q ∧ test (t := t) z b s q := by
  by_cases e : ∀ p : c.Cond, ∃ q, q ≤ p ∧ b (z s,q)
  · obtain ⟨q,hq,g⟩ := e ⟨r,hr⟩
    exact ⟨q.val,q.property,hq,fun _ => by rwa [show c.pack q.val = q from Cond.ext (pack_ok q.property)]⟩
  · exact ⟨r,hr,incl.refl _,fun l => (e l).elim⟩

end Prepare.Schedule
end
end Puente
