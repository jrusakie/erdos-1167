import Certificado.Malla

/-! The colouring on χ before changing cofinality. The direction
of an edge is immaterial as we will only read increasing pairs. -/
namespace Puente

noncomputable section
variable {M : Type} [SetModel M] {k μ χ : Ic M}

structure Obstacle (χ : Ic M) (c : χ.V → χ.V → Om M) : Prop where
  df : Df M (fun z : χ.V × χ.V => c z.1 z.2)
  tri : ∀ i, i ≠ Om.zero → ∀ x y z, x < y → y < z → c x y = i → c x z = i → c y z = i → False
  hit : ∀ p : χ.V → Prop, Df M p → Cof p →
    ∃ x y, p x ∧ p y ∧ x < y ∧ c x y ≠ Om.zero

theorem Witness.obstacle (w : Witness k μ) : ∃ c, Obstacle μ.succ c := by
  obtain ⟨E,e⟩ := Transversal.net_local
    (t := μ) ⟨w.uncountable,w.limit,w.sch⟩ rfl
  have d := e.df
  obtain ⟨f,df,j⟩ := Ic.mk_le.mp (show Ic.mk M μ.cf.V ≤ Ic.mk M (Om M) from
    ((Ic.mk_V _).trans w.cf).trans_le (Ic.mk_el _).ge)
  let R (z : μ.succ.V × μ.succ.V) (n : Om M) :=
    (n = Om.zero ∧ ∀ i, ¬ E i z.1 z.2) ∨ ∃ i, E i z.1 z.2 ∧ n = Om.succ (f i)
  have ex (z) : ∃ n, R z n := by
    by_cases h : ∃ i, E i z.1 z.2
    · obtain ⟨i,l⟩ := h
      exact ⟨_,Or.inr ⟨i,l,rfl⟩⟩
    · exact ⟨_,Or.inl ⟨rfl,not_exists.mp h⟩⟩
  obtain ⟨c,dc,hc⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) ex
  have pos (x y : μ.succ.V) (n) (hn : n ≠ Om.zero) (l : c (x,y) = n) :
      ∃ i, E i x y ∧ n = Om.succ (f i) := by
    subst n
    exact (hc (x,y)).resolve_left (fun h => hn h.1)
  refine ⟨fun x y => c (x,y),dc,?_,?_⟩
  · intro n hn x y z _ _ xy xz yz
    obtain ⟨i,a,r⟩ := pos _ _ n hn xy
    obtain ⟨u,b,s⟩ := pos _ _ n hn xz
    obtain ⟨v,g,t⟩ := pos _ _ n hn yz
    exact e.tri i x y z a ((j (Om.succ_inj (r.symm.trans s))).symm ▸ b)
      ((j (Om.succ_inj (r.symm.trans t))).symm ▸ g)
  · intro p dp co
    obtain ⟨b,hb⟩ := e.hit {x | p x} dp (μ.lt_succ.le.trans (w.regular.large dp co))
    obtain ⟨a,l⟩ := Ic.later (w.uncountable.trans μ.lt_succ) b
    obtain ⟨y,hy,r⟩ := co a
    obtain ⟨x,hx,xy,i,hit⟩ := hb y (l.trans_le r)
    refine ⟨x,y,hx,hy,xy,fun eq => ?_⟩
    rcases hc (x,y) with h|⟨j,_,hj⟩
    · exact h.2 i hit
    · exact Om.succ_ne_zero _ (hj.symm.trans eq)

end
end Puente
