import Certificado.Ramas
import Certificado.Paleta

/-!
The finite-palette case of Erdős–Dushnik–Miller on a regular domain.
An external infinite sequence is used only to obtain a *finite*
counterexample, which always has an internal code.
-/
namespace Puente.Partition
open StdTypes Dlt Set Cardinal
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ]
  {l : Ic M} {k : Γ → Ic M} {f : Finset l.V → Γ}

theorem finite_contra [Finite Γ] (a : Γ) (small : ∀ i, i ≠ a → k i < Ic.omega M)
    (bad : Bad k 2 f) {x : ℕ → l.V} (hx : StrictMono x)
    (cl : ∀ m n, m < n → f {x m,x n} ≠ a) : False := by
  have : Nonempty Γ := ⟨a⟩
  let c (s : Finset ℕ) := f (s.image x)
  obtain ⟨i,Y,hY,h⟩ := Erdos1167.ramsey 2 (lt_aleph0_iff_finite.mpr (inferInstance : Finite Γ)) ℕ mk_nat c
  have pair (m : ℕ) (hm : m ∈ Y) (n : ℕ) (hn : n ∈ Y) (l : m < n) :
      f {x m,x n} = i := by
    simpa [c] using (hom2_iff (i := i) (f := c)).mp h m hm n hn l
  have ne : i ≠ a := by
    have inf : Y.Infinite := Set.infinite_coe_iff.mp (infinite_iff.mpr hY.ge)
    obtain ⟨u,hu⟩ := inf.nonempty
    obtain ⟨v,hv,uv⟩ := inf.exists_gt u
    rw [← pair u hu v hv uv]
    exact cl u v uv
  obtain ⟨n,e⟩ := Ic.finite_iff.mp (small i ne)
  obtain ⟨s,_,hs,eq⟩ := exists_superset (t := ∅) (X := Y) (r := n) (by simp) (Nat.zero_le _)
    (by rw [hY]; exact natCast_le_aleph0)
  have ds := finite_df (M := M) (s.image x).finite_toSet
  refine bad.2 i _ ds ?_ (hom2_iff.mpr ?_)
  · rw [e,nat_le_num ds]
    exact (mk_coe_finset (s := s.image x) |>.trans (congrArg _ ((Finset.card_image_of_injective _ hx.injective).trans eq))).ge
  · intro y hy z hz l
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact pair _ (hs hu) _ (hs hv) (hx.lt_iff_lt.mp l)

theorem sparse [Finite Γ] (a : Γ)
    (small : ∀ i, i ≠ a → k i < Ic.omega M) (bad : Bad k 2 f) :
    ∃ Y : Set l.V, Df M (fun x => x ∈ Y) ∧ l ≤ countIn M Y ∧
      ∀ x ∈ Y, num M (fun y => y ∈ Y ∧ x < y ∧ f {x,y} ≠ a) < l := by
  by_contra! h
  let A := {Y : Set l.V // Df M (fun x => x ∈ Y) ∧ l ≤ countIn M Y}
  choose x hx hb using (fun Y : A => h Y.val Y.property.1 Y.property.2)
  have df := bad.1
  let step (Y : A) : A := ⟨{y | y ∈ Y.val ∧ x Y < y ∧ f {x Y,y} ≠ a},by
    have dy := Y.property.1
    exact ⟨by fun_prop,hb Y⟩⟩
  let seq : ℕ → A := Nat.rec (motive := fun _ => A)
    ⟨univ,by simp; fun_prop,((enum_in M l.V).trans (Ic.mk_V l)).ge⟩ (fun _ => step)
  have mono : Antitone (fun n => (seq n).val) :=
    antitone_nat_of_succ_le fun _ _ h => h.1
  have pair (m n : ℕ) (l : m < n) :
      x (seq m) < x (seq n) ∧ f {x (seq m),x (seq n)} ≠ a :=
    (show x (seq n) ∈ (step (seq m)).val from mono (Nat.succ_le_of_lt l) (hx (seq n))).2
  exact finite_contra a small bad (x := fun n => x (seq n)) (fun m n l => (pair m n l).1)
    (fun m n l => (pair m n l).2)

theorem edm_regular [Finite Γ] (reg : l.Regular) (a : Γ) (ha : k a ≤ l)
    (small : ∀ i, i ≠ a → k i < Ic.omega M) (bad : Fails l 2 k) : False := by
  obtain ⟨f,bad⟩ := bad
  have df := bad.1
  obtain ⟨Y,dy,big,sp⟩ := sparse a small bad
  obtain ⟨t,dt,ht⟩ := choice (M := M) (R := fun x y => y ∈ Y ∧ x ≤ y) (by fun_prop) (Ic.full_cof dy big)
  obtain ⟨s,ds,hs⟩ := choice (M := M)
    (R := fun x b => t x ≤ b ∧ ∀ y, y ∈ Y ∧ t x < y ∧ f {t x,y} ≠ a → y < b)
    (by simp only [ne_eq]; fun_prop) (by
      intro x
      obtain ⟨b,hb⟩ := reg.bdd (by simp only [ne_eq]; fun_prop) (sp (t x) (ht x).1)
      exact ⟨max (t x) b,le_max_left _ _,fun y hy => (hb y hy).trans_le (le_max_right _ _)⟩)
  obtain ⟨e,de,me,sep⟩ := reg.spaced ds
  let j (x : l.V) := t (e x)
  have dj : Df M j := by unfold j; fun_prop
  have lt (x y : l.V) (l : x < y) : s (e x) < j y := (sep x y l).trans_le (ht (e y)).2
  have mj : StrictMono j := fun x y l => (hs (e x)).1.trans_lt (lt x y l)
  refine bad.2 a _ (df_range dj) (by rw [count_range dj mj.injective,Ic.mk_V]; exact ha)
    (hom2_iff.mpr ?_)
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ l
  by_contra ne
  exact (not_lt_of_ge (lt x y (mj.lt_iff_lt.mp l)).le)
    ((hs (e x)).2 _ ⟨(ht (e y)).1,l,ne⟩)

end
end Puente.Partition
