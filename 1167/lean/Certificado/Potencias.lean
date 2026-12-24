import Certificado.Bits

/-! Corollary 25.7 and the double power set colouring under internal GCH. -/
namespace Puente.Partition
open StdTypes Dlt Set
noncomputable section
variable {M Γ W J : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  {l : Ic M} {k : Γ → Ic M}

theorem Wide.chains {c : W → W → J} (h : Wide M l c) (hi : Ic.omega M ≤ l)
    {X : Set W} (dx : Df M (fun x => x ∈ X)) (big : l ≤ countIn M X)
    (chain : Chains c X) : False := by
  obtain ⟨e,de,m,he⟩ := IWO.inside dx big
  obtain ⟨x⟩ := l.V_pos hi
  obtain ⟨y,xy⟩ := Ic.V_gt hi x
  refine h.tail hi de m y (c (e x) (e y)) ?_
  intro u v yu uv
  exact ((chain _ (he x) _ (he y) _ (he u) (m xy) (m yu)).trans
    (chain _ (he y) _ (he u) _ (he v) (m yu) (m uv))).symm

theorem k3 (ch : CHolds M) (sing : l.Singular) (big : Ic.omega M ≤ Ic.mk M Γ)
    (sm : l.cf ≤ (Ic.mk M Γ).exp) (a : Γ) (ha : l ≤ k a) (low : ∀ i, Ic.nat M 4 ≤ k i) :
    Fails l.exp 3 k := by
  rw [ch l sing.inf]
  have := l.succ.V_pos (sing.inf.trans l.lt_succ.le)
  obtain ⟨c,dc,hc⟩ := wide sing
  obtain ⟨f,df,hf⟩ := bit_step dc big ((Ic.mk_V _).trans_le sm) a
  refine ⟨f,df,?_⟩
  intro i X dx h hom
  obtain ⟨rfl,chain⟩ := hf i X dx ((low i).trans h) hom
  exact hc.chains sing.inf dx (ha.trans h) chain

theorem double_power (hi : Ic.omega M ≤ l) (big : Ic.omega M ≤ Ic.mk M Γ)
    (sm : l ≤ (Ic.mk M Γ).exp) (low : ∀ i, Ic.nat M 4 ≤ k i) :
    Fails l.exp 3 k := by
  have := l.exp.V_pos (hi.trans l.lt_exp.le)
  obtain ⟨c,dc,hc⟩ := triangle (hi.trans_eq (Ic.mk_V l).symm)
    (W := l.exp.V) (by rw [Ic.mk_V,Ic.mk_V])
  obtain ⟨j,_⟩ := Ic.infinite.mp big
  obtain ⟨f,df,hf⟩ := bit_step dc big ((Ic.mk_V _).trans_le sm) (j Om.zero)
  refine ⟨f,df,?_⟩
  intro i X dx h hom
  obtain ⟨_,chain⟩ := hf i X dx ((low i).trans h) hom
  obtain ⟨x,m,hx⟩ := few dx ((low i).trans h)
  have link (a b d : Fin 4) (ab : a < b) (bd : b < d) : c (x a) (x b) = c (x b) (x d) :=
    chain _ (hx a) _ (hx b) _ (hx d) (m ab) (m bd)
  exact hc (x 1) (x 2) (x 3) (m (by decide)) (m (by decide))
    ((link 0 1 2 (by decide) (by decide)).symm.trans (link 0 1 3 (by decide) (by decide)))
    (link 1 2 3 (by decide) (by decide))

omit [Founded M] [Cod M Γ] [Small M Γ] in
theorem next_low {r : ℕ} (low : ∀ i, Ic.nat M r ≤ k i) (i : Γ) :
    Ic.nat M (r+1) ≤ Next k i :=
  (Ic.plus_nat M r).ge.trans (Ic.plus_mono (low i))

theorem power_pair (hi : Ic.omega M ≤ l) (big : Ic.omega M ≤ Ic.mk M Γ)
    (sm : l ≤ (Ic.mk M Γ).exp) (low : ∀ i, Ic.nat M 3 ≤ k i) : Fails l 2 k := by
  have := l.V_pos hi
  exact no_triangle low big ((Ic.mk_V _).trans_le sm)

end
end Puente.Partition
