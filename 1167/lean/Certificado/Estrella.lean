import Certificado.Subconjuntos
import Certificado.Patrones

/-!
Internal version of the star argument of Erdos1167/Delta.lean (EHMR
Lemma 23.12). The upward case uses a definable choice of later points,
never an arbitrary external image of an infinite set. The downward
case really is finite and can use the finite pattern calculation.
-/
namespace Puente.Dlt
open StdTypes Set Cardinal Puente.Partition
noncomputable section
variable {M Λ Γ : Type} [SetModel M] [Cod M Λ] [Small M Λ] [LinearOrder Λ] [IWO M Λ]
  [WellFoundedLT Λ] [Nonempty Λ] {r : ℕ} {X : Set (Pt M Λ)} {Q : Finset Λ → Prop}

theorem Up.internal (hX : Up X) (dx : Df M (fun x => x ∈ X)) (hne : X.Nonempty)
    (h : Hom (r+1) X (fun s => Q (delta s))) :
    ∃ D : Set Λ, Df M (fun x => x ∈ D) ∧ countIn M X ≤ (countIn M D).plus ∧ Hom r D Q := by
  let X₀ : Set (Pt M Λ) := {x | x ∈ X ∧ ∃ y ∈ X, x < y}
  have d0 : Df M (fun x => x ∈ X₀) := by unfold X₀; simp only [Set.mem_ofPred_eq]; fun_prop
  have : Nonempty (Pt M Λ) := hne.to_subtype.map Subtype.val
  obtain ⟨g,dg,hg⟩ := choose_part (M := M) (p := fun x => x ∈ X₀)
    (R := fun x y => y ∈ X ∧ x < y) d0 (by fun_prop) fun _ hx => hx.2
  have hd : ∀ x ∈ X, ∀ y ∈ X, x < y → dl x y = dl x (g x) := fun x hx y hy hxy => by
    obtain ⟨h1,h2⟩ := hg x ⟨hx,y,hy,hxy⟩
    rcases lt_trichotomy y (g x) with h3|h3|h3
    · exact (hX.dl_eq hx hy h1 hxy h3).symm
    · rw [← h3]
    · exact hX.dl_eq hx h1 hy h2 h3
  let d (x : Pt M Λ) := dl x (g x)
  have dd : Df M d := by unfold d; fun_prop
  have hmon : StrictMonoOn d X₀ := fun x hx y hy hxy => by
    change dl x (g x) < dl y (g y)
    rw [← hd x hx.1 y hy.1 hxy]
    exact hX x hx.1 y hy.1 _ (hg y hy).1 hxy (hg y hy).2
  refine ⟨d '' X₀,df_image d0 dd,?_,fun u hu huX => ?_⟩
  · rw [count_image d0 dd hmon.injOn]
    by_cases hl : ∃ m ∈ X, ∀ y ∈ X, y ≤ m
    · obtain ⟨m,hm,hm1⟩ := hl
      refine num_one_more dx d0 m fun x hx => ?_
      exact (hm1 x hx).eq_or_lt.imp_right fun l => ⟨hx,m,hm,l⟩
    · push Not at hl
      exact (count_mono dx d0 fun x hx => ⟨hx,hl x hx⟩).trans (Ic.le_plus _)
  · obtain ⟨t,htX,rfl⟩ := Finset.subset_set_image_iff.mp huX
    rw [Finset.card_image_of_injOn (hmon.injOn.mono htX)] at hu
    obtain ⟨m,hm,hm1⟩ : ∃ m ∈ X, ∀ x ∈ t, x < m := by
      rcases t.eq_empty_or_nonempty with rfl | hne'
      · obtain ⟨m,hm⟩ := hne
        exact ⟨m,hm,by simp⟩
      · obtain ⟨_,m,hm,ham⟩ := htX (t.max'_mem hne')
        exact ⟨m,hm,fun x hx => (t.le_max' x hx).trans_lt ham⟩
    have hl : (t.sort ++ [m]).Pairwise (· < ·) :=
      List.pairwise_append.2 ⟨pairwise_sort_lt t,by simp,by simpa using hm1⟩
    have h1 : ∀ x ∈ t.sort ++ [m], x ∈ X := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact (htX (by simpa using hx)).1
      · rw [List.mem_singleton.1 hx]; exact hm
    have h2 := h.of_list hl (by simp [hu]) h1
    have h3 : delta (t.sort ++ [m]).toFinset = t.image d := by
      rw [delta,sort_toFinset hl,consec_eq_map_dropLast (d := d)
        (hl.imp_of_mem fun hx hy hxy => hd _ (h1 _ hx) _ (h1 _ hy) hxy),List.dropLast_concat]
      ext i
      simp
    rwa [h3] at h2

theorem finite_count {A : Type} [Cod M A] [Small M A] {Y : Set A} (h : Y.Finite) :
    ∃ n : ℕ, countIn M Y = Ic.nat M n ∧ #Y = n := by
  obtain ⟨n,e⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_iff_set_finite.mpr h)
  exact ⟨n,le_antisymm ((num_le_nat (M := M) (finite_df h)).mpr e.le)
    ((nat_le_num (finite_df h)).mpr e.ge),e⟩

variable [Founded M]

omit [IWO M Λ] in
theorem Down.internal (hX : Down X) (hne : X.Nonempty)
    (h : Hom (r+1) X (fun s => Q (delta s))) :
    ∃ D : Set Λ, Df M (fun x => x ∈ D) ∧ countIn M X ≤ (countIn M D).plus ∧ Hom r D Q := by
  obtain ⟨D,e,t⟩ := hX.exists_set hne h
  have fx := lemma_23_8 hX
  have fd := Cardinal.lt_aleph0_iff_set_finite.mp ((self_le_add_right (#D) 1).trans_lt
    (e.trans_lt (Cardinal.lt_aleph0_iff_set_finite.mpr fx)))
  obtain ⟨n,x,ex⟩ := finite_count (M := M) fx
  obtain ⟨m,d,ed⟩ := finite_count (M := M) fd
  refine ⟨D,finite_df fd,?_,t⟩
  rw [x,d,Ic.plus_nat,Ic.nat_mono]
  rw [ed,ex,← Nat.cast_succ] at e
  exact le_of_eq (Nat.cast_injective e.symm)

variable [Cod M Γ] {k : Γ → Ic M} {f : Finset Λ → Γ} {i : Γ}

omit [Founded M] [Cod M Γ] in
theorem ext_size {A : Type} [Cod M A] [Small M A] {Y : Set A}
    (dy : Df M (fun x => x ∈ Y)) (low : Ic.nat M (r+1) ≤ k i)
    (sz : Next k i ≤ countIn M Y) : ((r+1+1 : ℕ) : Cardinal.{0}) ≤ #Y :=
  (nat_le_num dy).mp (by rw [← Ic.plus_nat]; exact (Ic.plus_mono low).trans sz)

theorem star (hf : Bad k r f) (low : Ic.nat M (r+1) ≤ k i)
    (dx : Df M (fun x => x ∈ X)) (sz : Next k i ≤ countIn M X)
    (hud : Up X ∨ Down X) (h : Hom (r+1) X fun s => f (delta s) = i) : False := by
  have ne : X.Nonempty := by
    rw [← nonempty_coe_sort,← mk_ne_zero_iff]
    exact ne_of_gt ((by simp : (0 : Cardinal.{0}) < ↑(r+1+1 : ℕ)).trans_le (ext_size dx low sz))
  obtain ⟨D,dd,b,t⟩ := hud.elim (fun e => e.internal (Q := fun s => f s = i) dx ne h) (fun e => e.internal (Q := fun s => f s = i) ne h)
  exact hf.2 i D dd (Ic.plus_le.mp (sz.trans b)) t

theorem star_up (hr : 2 ≤ r) (hf : Bad k r f) (low : Ic.nat M (r+1) ≤ k i)
    (dx : Df M (fun x => x ∈ X)) (sz : Next k i ≤ countIn M X)
    (h : Hom (r+1) X fun s => Up (s : Set (Pt M Λ)) ∧ f (delta s) = i) : False := by
  have hX := (Nat.cast_le.mpr (Nat.le_succ (r+1))).trans (ext_size dx low sz)
  exact star hf low dx sz (.inl ((h.imp fun _ _ _ a => a.1).up (by omega) hX))
    (h.imp fun _ _ _ a => a.2)

end
end Puente.Dlt
