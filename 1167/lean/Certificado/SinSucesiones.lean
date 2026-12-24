import Certificado.Inferiores

/-! No new sequences on small domains. The induction includes
endpoints that carry no measure. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S I : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  {k χ : Ic M} (c : Sequence k χ) {e a : Point k}

def Joint (c : Sequence k χ) (I S : Type) [Cod M I] [Cod M S] [Small M I] [Small M S]
    (e : Point k) : Prop :=
  ∀ t : Fn M I (Code k S), (∀ i, c.Name e (t i)) → ∀ p, c.Adm e p →
    ∃ q, c.Adm e q ∧ q ≼ p ∧ ∀ i, ∃ s, t i (q,s)

theorem joint_step (hi : Ic.mk M I ≤ χ.exp) (hs : Ic.mk M S ≤ χ.exp)
    (ih : ∀ a, a < e → c.Joint I S a) : c.Joint I S e := by
  intro t names p h
  rcases h.nonempty_or_fixed with ⟨v,hv,r,m⟩|f
  · obtain ⟨a,ma,mx⟩ := Fnt.max v.1.df hv.fin m
    have l := hv.below ma
    obtain ⟨B,dB,g⟩ := choice (M := M) (R := fun i b => c.Pure e (t i) b) (by fun_prop)
      fun i => (names i).pure fun ⟨_,u⟩ => hs.trans_lt u.n.large
    let H : Sub k := ⟨fun x => v.2 x ∧ ∀ i, B i x,by fun_prop⟩
    have b : c.Big e H := hv.big.inter (big_meet (fun ⟨_,u⟩ => hi.trans_lt u.n.large)
      (B := fun i x => B i x) (by fun_prop) fun i => (g i).1)
    let T : Fn M I (Code k S) := ⟨fun i => c.lowCode e a H (t i),by fun_prop⟩
    have w (i) : c.Name a (T i) := ((g i).shrink (names i) b (fun _ x => x.2 i)).name (names i) l
    obtain ⟨q,hq,d,z⟩ := ih a l T w _ (hv.cut ma)
    exact ⟨_,hq.stem l b,(stem_mono _ _ _ d (C := H) (B := v.2) (fun _ x _ => x.1)).trans
      ((hv.at_max ma mx).trans r),z⟩
  refine ⟨p,h,.refl _,?_⟩
  intro i
  obtain ⟨q,g,z,s,w⟩ := (names i).dense _ h
  exact ⟨s,(names i).mono _ g _ h (f _ g z) _ w⟩

theorem no_sequences (hi : Ic.mk M I ≤ χ.exp) (hs : Ic.mk M S ≤ χ.exp)
    (e : Point k) : c.Joint I S e := by
  by_contra v
  obtain ⟨x,n,f⟩ := IWO.min (M := M) (p := fun b => ¬c.Joint I S b)
    (by unfold Joint; fun_prop) ⟨e,v⟩
  exact n (c.joint_step hi hs fun y l => Classical.byContradiction fun b => l.not_ge (f y b))

end
end Puente.Mag.Sequence
