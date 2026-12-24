import Fragmento.Partitura
import Fragmento.Listas

/-!
For the terminal action it suffices to admit rows of size less than k.
Here we count the small traces. A decision action for them induces an
action for the unrestricted traces by an almost everywhere equality.
-/
namespace Puente.Bounded.Finite
open Filter Prepare Prepare.Schedule
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] [Small M A]
  {c : Schedule M} {k : Ic M} {t : Sky c.k}

theorem conditions (c : Schedule M) (i : 1 ≤ c.depth) : Ic.mk M c.Cond ≤ c.k.tower c.depth := by
  refine le_trans (b := Ic.mk M (El c.poset)) (Ic.mk_le.mpr ?_)
    ((Ic.mk_el _).trans_le (Short.poset_size_tight c i))
  exact ⟨fun p => ⟨p.val,c.mem.mpr p.property⟩,by fun_prop,fun _ _ h => Cond.ext
    (congrArg (fun a : El c.poset => a.val) h)⟩

abbrev Tiny (k : Ic M) (A : Type) [Cod M A] [Small M A] :=
  {z : Fn M A Prop // num M z < k}

instance tinyD (k : Ic M) (A : Type) [Cod M A] [Small M A] :
    Fact (Df M (fun z : Fn M A Prop => num M z < k)) := ⟨by fun_prop⟩

theorem tinySize (h : Ic.omega M ≤ k) {m : ℕ} (i : 1 ≤ m)
    (u : Ic.mk M A ≤ k.tower m) : Ic.mk M (Tiny k A) ≤ k.tower m := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  rw [Ic.tower_succ] at u ⊢
  exact enums_size (Ic.tower_hi h n) (k.tower_ge _) u
    (f := fun z : Tiny k A => z.val) (by fun_prop) Subtype.val_injective
    (fun z => z.property.le)

theorem restrictTrace {z : t.S → Fn M A Prop} (d : Df M z) :
    ∃ w : t.S → Tiny c.k A, Df M w ∧ ∀ s, num M (z s) < c.k → (w s).val = z s := by
  let a : Fn M A Prop := ⟨fun _ => False,by fun_prop⟩
  have ha : num M a < c.k :=
    (num_empty (p := a) (fun _ q => q) _).trans_lt c.high.uncountable
  refine choice (M := M) (R := fun s (q : Tiny c.k A) =>
    num M (z s) < c.k → q.val = z s) (by fun_prop) ?_
  intro s
  by_cases e : num M (z s) < c.k
  · exact ⟨⟨z s,e⟩,fun _ => rfl⟩
  exact ⟨⟨a,ha⟩,fun h => (e h).elim⟩

theorem enlarge {z : t.S → Fn M A Prop} {w : t.S → Tiny c.k A}
    (h : ∀ s, num M (z s) < c.k → (w s).val = z s)
    (g : Normal c.k t.D (fun s x => z s x)) (a : Action M t.D w c.Cond) :
    Nonempty (Action M t.D z c.Cond) := by
  refine ⟨⟨a.go,a.df,a.mono,a.master,?_⟩⟩
  intro R dr dense p
  obtain ⟨q,hq,b⟩ := a.decide (fun u r => R u.val r)
    (dr.comp (f := fun y : Tiny c.k A × c.Cond => (y.1.val,y.2)) (by fun_prop))
    (fun u => dense u.val) p
  refine ⟨q,hq,?_⟩
  filter_upwards [b,g.small] with s m l
  obtain ⟨r,v,e⟩ := m
  rw [h s l] at v
  exact ⟨r,v,e⟩

end
end Puente.Bounded.Finite
