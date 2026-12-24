import Certificado.Altos
import Certificado.Etiquetas
import Certificado.Huecos
import Erdos1167.PairTools1

/-!
The extra-word construction with an infinite internal palette. We
choose disjoint colours for the two sorts of words and shift the old
colours upwards in the target order. Finite palettes with finite
targets instead admit finite homogeneous witnesses by Ramsey.
-/
namespace Puente.Partition
open StdTypes Dlt Set Cardinal
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l : Ic M} {k : Γ → Ic M} {r : ℕ}

theorem palette (hr : 3 ≤ r) (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M (r+1) ≤ k i) (dk : Df M k) [Infinite Γ] (hA : Fails l r k) :
    Fails l.exp (r+1) (Next k) := by
  classical
  have := l.V_pos hi
  obtain ⟨j,b,dj,ij,hj,_,ib,_,dis,_⟩ :=
    reserve k dk (fun _ => True) (by fun_prop) infinite_univ
  obtain ⟨i,ii⟩ := exists_injective_nat (List Bool ⊕ List Bool)
  let a (w : List Bool ⊕ List Bool) := b (i w)
  have ia : Function.Injective a := ib.comp ii
  have sep (w : List Bool ⊕ List Bool) (x : Γ) : a w ≠ j x := dis _ _
  obtain ⟨f,hf⟩ := hA
  have df := hf.1
  let X := Pt M l.V
  let normal (s : Finset (Pt M l.V)) := Up (s : Set X) ∨ Down (s : Set X)
  let t (s : Finset (Pt M l.V)) :=
    if s.card = r+1 ∧ ¬ normal s then a (.inr (zeta s)) else j (f (delta s))
  let g (s : Finset (Pt M l.V)) :=
    if s.card = r+1 ∧ ¬ Mono (s : Set X) then a (.inl (eta s)) else t s
  have dt : Df M t := by
    refine (indexed_zeta (s := fun s : Finset (Pt M l.V) => s) Df.id).label
      (fun z => a (.inr z)) (p := fun s => s.card = r+1 ∧ ¬normal s)
      (by unfold normal X; fun_prop) (n := r-1) (fun s h => ?_) (by fun_prop)
    simp [h.1]
  have dg : Df M g := by
    refine (indexed_eta (s := fun s : Finset (Pt M l.V) => s) Df.id).label
      (fun z => a (.inl z)) (p := fun s => s.card = r+1 ∧ ¬Mono (s : Set X))
      (by unfold X; fun_prop) (n := r) (fun s h => ?_) dt
    simp [h.1]
  have spec (s : Finset (Pt M l.V)) (hs : s.card = r+1) :
      (¬ Const (eta s) ∧ g s = a (.inl (eta s))) ∨
      (Mono (s : Set X) ∧ ¬ Const (zeta s) ∧ g s = a (.inr (zeta s))) ∨
      (Mono (s : Set X) ∧ normal s ∧ g s = j (f (delta s))) := by
    by_cases hm : Mono (s : Set X)
    · by_cases hn : normal s
      · exact .inr (.inr ⟨hm,hn,by simp [g,t,hm,hn]⟩)
      · exact .inr (.inl ⟨hm,fun h => hn ((const_zeta hm).mp h),by simp [g,t,hs,hm,hn]⟩)
    · exact .inl ⟨fun h => hm ((const_eta s).mp h),by simp [g,hs,hm]⟩
  refine via_points g dg fun c Y dy hy h => ?_
  have size := ext_size dy (low c) hy
  have layer := (Nat.cast_le.mpr (Nat.le_succ (r+1))).trans size
  obtain ⟨s,_,hsY,hs⟩ := exists_superset (t := ∅) (by simp) (Nat.zero_le _) layer
  have e := h s hs hsY
  rcases spec s hs with ⟨n,w⟩|⟨_,n,w⟩|⟨_,_,w⟩
  · have key := e.symm.trans w
    refine n (lemma_23_2 size (h.imp fun u hu _ hu' => ?_))
    rcases spec u hu with ⟨_,v⟩|⟨_,_,v⟩|⟨_,_,v⟩
    · rw [K,Sum.inl.inj (ia (v.symm.trans (hu'.trans key)))]
    · exact nomatch ia (v.symm.trans (hu'.trans key))
    · exact (sep _ _ (key.symm.trans (hu'.symm.trans v))).elim
  · have key := e.symm.trans w
    refine n (lemma_23_7 size (h.imp fun u hu _ hu' => ?_))
    rcases spec u hu with ⟨_,v⟩|⟨hm,_,v⟩|⟨_,_,v⟩
    · exact nomatch ia (v.symm.trans (hu'.trans key))
    · refine ⟨hm,?_⟩
      rw [Sum.inr.inj (ia (v.symm.trans (hu'.trans key)))]
    · exact (sep _ _ (key.symm.trans (hu'.symm.trans v))).elim
  · have key := e.symm.trans w
    have old : Hom (r+1) Y (fun u => (Mono (u : Set X) ∧ normal u) ∧ f (delta u) = f (delta s)) := by
      refine h.imp fun u hu _ h' => ?_
      rcases spec u hu with ⟨_,v⟩|⟨_,_,v⟩|⟨hm,hn,v⟩
      · exact (sep _ _ (v.symm.trans (h'.trans key))).elim
      · exact (sep _ _ (v.symm.trans (h'.trans key))).elim
      · exact ⟨⟨hm,hn⟩,ij (v.symm.trans (h'.trans key))⟩
    have z : Next k (f (delta s)) ≤ countIn M Y :=
      (Ic.plus_mono (hj _)).trans (key ▸ hy)
    exact Dlt.star hf (low _) dy z (lemma_23_4 (by omega) layer (old.imp fun _ _ _ a => a.1)).2
      (old.imp fun _ _ _ a => a.2)

omit [Small M Γ] in
theorem finite_targets [Nonempty Γ] (hi : Ic.omega M ≤ l) (h : ∀ i, k i < Ic.omega M)
    (neg : Fails l r k) : Infinite Γ := by
  by_contra! hΓ
  have hn : Ic.mk M ℕ ≤ l := by
    have e : Ic.mk M ℕ = Ic.omega M := by
      apply le_antisymm
      · rw [Ic.omega,← Ic.mk_el]
        exact Ic.mk_le.mpr ⟨numeral M,by fun_prop,(numeral_mono M).injective⟩
      · exact Ic.inf_iff.mpr inferInstance
    exact e.trans_le hi
  obtain ⟨f,hf⟩ := neg.on_type hn
  obtain ⟨c,Y,hY,hom⟩ := Erdos1167.ramsey r (lt_aleph0_iff_finite.mpr hΓ) ℕ mk_nat f
  obtain ⟨n,e⟩ := Ic.finite_iff.mp (h c)
  obtain ⟨s,_,hs,eq⟩ := exists_superset (t := ∅) (X := Y) (r := n) (by simp) (Nat.zero_le _)
    (by rw [hY]; exact natCast_le_aleph0)
  have ds := finite_df (M := M) s.finite_toSet
  exact hf.2 c _ ds (by rw [e,nat_le_num ds]; exact (mk_coe_finset (s := s) |>.trans (congrArg _ eq)).ge) fun u hu hu' => hom u hu (hu'.trans hs)

/-- All higher exponents, arbitrary internal targets and palettes. -/
theorem step_high (M : Type) [SetModel M] [Founded M] (r : ℕ) (hr : 4 ≤ r) : Step M r := by
  intro l hi Γ _ _ _ k dk low neg
  by_cases h : ∃ a, Ic.omega M ≤ k a
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := exists_ne a
    exact cond_d hr hi low a b hb.symm ha neg
  · push Not at h
    have := finite_targets hi h neg
    exact palette (by omega) hi low dk neg

/-- With infinitely many colours the same conclusion covers triples. -/
theorem step_three_many (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M 4 ≤ k i) (dk : Df M k) [Infinite Γ] (neg : Fails l 3 k) :
    Fails l.exp 4 (Next k) :=
  palette (by decide) hi low dk neg

end
end Puente.Partition
