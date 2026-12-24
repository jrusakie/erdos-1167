import Certificado.Renglon

/-! Synthesis of a row in the old model for every new condition. -/
namespace Puente.Prepare.Schedule
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {F : GenericFilter c.Low}
  [hF : Fact (Gen M F)] {p q : c.Cond} {R S : M} {u : Upper F}

structure Safe (u : Upper F) (R : M) : Prop where
  pool : incl R (Prepare.pool (c.L c.last) (c.W c.last))
  small : Ic.card R < c.k
  unique : ∀ t, t ε R → ∀ z y, reports F t z → reports F t y → z = y
  agree : ∀ t, t ε R → ∀ z, reports F t z → u.val z

theorem Safe.union (h : Safe u R) (g : Safe u S) : Safe u (un R S) := by
  refine ⟨incl.join h.pool g.pool,c.high.un_lt h.small g.small,fun t m => ?_,fun t m => ?_⟩
  · exact (mem_un.mp m).elim (h.unique t) (g.unique t)
  · exact (mem_un.mp m).elim (h.agree t) (g.agree t)

theorem Safe.of_le {e : NoFold F c.k} {g : Gm F (cut p)} (l : u ≤ eval e p g) :
    Safe u (row p.val c.k) :=
  ⟨(p.property.pass c.last).2.1,p.property.width c.last,
    fun _ m _ _ a b => (consistent g m m a b).1 rfl,fun _ m z a => l z ⟨_,m,a⟩⟩

theorem represent [Countable M] (u : Upper F) :
    ∃ R : M, Safe u R ∧ ∀ z, u.val z → ∃ t, t ε R ∧ reports F t z := by
  by_cases a : ∃ z, u.val z
  · have : Fact (Df (Ext M F) u.val.toFun) := ⟨u.val.df⟩
    have : Nonempty {z // u.val z} := ⟨⟨a.choose,a.choose_spec⟩⟩
    have l := u.property.1
    rw [num_sub] at l
    obtain ⟨b,w⟩ := cover_any c.high.inf l
    obtain ⟨v,dv,j⟩ := w.surj
    obtain ⟨f,d,pool,h⟩ := terms (F := F) (f := fun x => (v x).val) (by fun_prop)
    have m {t : M} : t ε img f ↔ ∃ i, t = f i := mem_img d
    refine ⟨img f,⟨?_,(Ic.card_img d).trans_lt (Ic.below_lt b),?_,?_⟩,?_⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := m.mp ht
      exact pool i
    · intro t ht z y r s
      obtain ⟨i,rfl⟩ := m.mp ht
      exact ((h i z).mp r).trans ((h i y).mp s).symm
    · intro t ht z r
      obtain ⟨i,rfl⟩ := m.mp ht
      rw [(h i z).mp r]
      exact (v (up i)).property
    · intro z hz
      obtain ⟨i,w⟩ := j ⟨z,hz⟩
      exact ⟨_,m.mpr ⟨dn i,rfl⟩,(h (dn i) z).mpr (congrArg Subtype.val w.symm)⟩
  · exact ⟨emp,⟨incl.empty _,Ic.card_emp c.high.inf,
      fun t h => (not_mem_emp t h).elim,fun t h => (not_mem_emp t h).elim⟩,
      fun z hz => (a ⟨z,hz⟩).elim⟩

/-- An entire row is locally coherent. Failure of coherence has a
definable witness at a single condition, hence is avoidable at once. -/
theorem Safe.localize (h : Safe u R) :
    ∃ r, Gm F r ∧ Coherent (c.L c.last) (c.W c.last) r.val R := by
  let Bad (r : c.Low) :=
    ∃ t, t ε R ∧ ∃ v, v ε R ∧ ∃ x y : c.Points, ∃ b d : Prop,
      fires (c.L c.last) t r.val x.val b ∧ fires (c.L c.last) v r.val y.val d ∧
        ¬ ((t = v → x.val = y.val) ∧ (x.val = y.val → b = d))
  obtain ⟨r,hr,l⟩ := hF.out.avoid (D := Bad) (by unfold Bad; fun_prop) fun r hr n => by
    obtain ⟨t,mt,v,mv,x,y,b,d,f,g,e⟩ := n
    have a : reports F t (up x,b) := ⟨r,hr,f⟩
    have w : reports F v (up y,d) := ⟨r,hr,g⟩
    apply e
    constructor
    · rintro rfl
      exact congrArg (fun z : Bits F => (dn z.1).val) (h.unique t mt _ _ a w)
    · intro he
      have j : x = y := Subtype.ext he
      subst y
      exact u.property.2 _ _ _ (h.agree _ mt _ a) (h.agree _ mv _ w)
  refine ⟨r,hr,fun s hs j t mt v mv x hx y hy b d f g => ?_⟩
  exact by_contra fun n => l ⟨s,hs⟩ j ⟨t,mt,v,mv,⟨x,hx⟩,⟨y,hy⟩,b,d,f,g,n⟩

end
end Puente.Prepare.Schedule
