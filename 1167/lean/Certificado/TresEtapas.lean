import Certificado.AdelgazarCohen
import Certificado.SepararCohen

/-! Seventeen ground powers suffice. Neither the old cardinals of the
intermediate subsets nor the size of the full power set need be
identified in the extension. -/
namespace Puente
open StdTypes Tuples Checked Points OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Countable M] [Cod M X] [Small M X]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  {k : Ic M} {G : GenericFilter (Cohen k X)} [Fact (Gen M G)]

omit [Countable M] in
theorem Ic.tower_add (k : Ic M) (m n : ℕ) : k.tower (m+n) = (k.tower m).tower n := by
  induction n with
  | zero => rw [Nat.add_zero,Ic.tower_zero]
  | succ n ih => rw [← Nat.add_assoc,Ic.tower_succ,ih,Ic.tower_succ]

namespace Cohen
def level (k : Ic M) (n : ℕ) := k.tower (1+5*n)

omit [Countable M] in
theorem level_le (k : Ic M) (n : ℕ) : k.exp ≤ level k n := by
  have h : k.tower 1 = k.exp := by rw [Ic.tower_succ _ 0,Ic.tower_zero]
  exact h.ge.trans (k.tower_mono (Nat.le_add_right _ _))

omit [Countable M] in
theorem level_step (k : Ic M) (n : ℕ) : level k (n+1) = (level k n).tower 5 := by
  unfold level
  rw [Nat.mul_succ,← Nat.add_assoc,Ic.tower_add k (1+5*n) 5]

theorem three [Nonempty X] (a : k.Inacc) (j : (target G k).Inacc)
    (n : NoFold G k) (v : k.tower 16 < Ic.mk M W) :
    Three (target G k) (Ck M G W) := by
  obtain ⟨u⟩ := indexing n
  let P (i : ℕ) (p : Window (target G k) (Ck M G W)) :=
    ∃ t : Scene k X W, num M t.Y = (level k i).succ ∧ t.view u = p
  refine ⟨P,?_,?_⟩
  · intro B b c F d
    let D : Axes k X W := ⟨fun _ => ⟨fun _ => Classical.arbitrary X,by fun_prop⟩,by fun_prop⟩
    let R : Fn M W Prop := ⟨fun _ => True,by fun_prop⟩
    have l : (level k 2).tower 5 < num M R := by
      rw [← level_step]
      exact v.trans_eq num_all.symm
    obtain ⟨q,h,e,_⟩ := refine_set u a j D R (level_le k 2) l d
    exact ⟨q.view u,⟨q,h,rfl⟩,q.starts u a,e⟩
  rintro i _ ⟨p,h,rfl⟩ B b c F d
  have l : (level k i).tower 5 < num M p.Y := by rw [← level_step,h]; exact Ic.lt_succ _
  obtain ⟨q,r,e,f,U,s,g,w⟩ := refine_set u a j p.D p.Y (level_le k i) l d
  have m : p.After q :=
    ⟨fun x l => s x (w.sub x l),p.eqs,f,U,fun x l => p.sub x (s x l),g,w⟩
  exact ⟨_,⟨q,r,rfl⟩,m.next u a,e⟩

abbrev SiteSet (k : Ic M) (d : ℕ) := (k.tower d).V

theorem on_checked (a : k.Inacc) (j : (target G k).Inacc)
    (n : NoFold G k) {d : ℕ} (u : 17 ≤ d) (h : k.tower d ≤ Ic.mk M X) :
    Three (target G k) (Ck M G (SiteSet k d)) ∧
      Ic.mk (Ext M G) (Ck M G (SiteSet k d)) ≤ (target G k).exp := by
  have s := k.tower_hi a.inf d
  have : Nonempty X := ⟨(Ic.infinite.mp (s.trans h)).choose Om.zero⟩
  have v : k.tower 16 < Ic.mk M (SiteSet k d) := by
    refine lt_of_lt_of_le (Ic.lt_exp _) (le_trans ?_ (Ic.mk_V _).ge)
    rw [← Ic.tower_succ]; exact k.tower_mono u
  exact ⟨three a j n v,many G a ((Ic.pair_le s (Ic.mk_V _).le
    ((Ic.mk_V k).le.trans (k.tower_ge _))).trans h)⟩

abbrev Vertices (k : Ic M) := SiteSet k 18

theorem vertices (a : k.Inacc) (j : (target G k).Inacc)
    (n : NoFold G k) (h : k.tower 18 ≤ Ic.mk M X) :
    Three (target G k) (Ck M G (Vertices k)) ∧
      Ic.mk (Ext M G) (Ck M G (Vertices k)) ≤ (target G k).exp :=
  on_checked a j n (by decide : 17 ≤ 18) h

end Cohen
end
end Puente
