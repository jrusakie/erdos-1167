import Certificado.Indices

/-! Definability of the pattern tests and the whole difference set. -/
namespace Puente.Dlt
open StdTypes Set
noncomputable section
variable {M Λ Z : Type} [SetModel M] [Cod M Λ] [Small M Λ] [LinearOrder Λ] [IWO M Λ] [Cod M Z]

@[fun_prop] theorem df_lx {x y : Z → Pt M Λ} (dx : Df M x) (dy : Df M y) :
    Df M (fun z => lx (x z) (y z)) := by
  unfold lx
  fun_prop

variable [WellFoundedLT Λ] [Nonempty Λ]

@[fun_prop] theorem df_dl {x y : Z → Pt M Λ} (dx : Df M x) (dy : Df M y) :
    Df M (fun z => dl (x z) (y z)) := by
  refine Df.of_unique (p := fun z i => (x z = y z ∧ i = Classical.arbitrary Λ) ∨
    ((∀ j, j < i → x z j = y z j) ∧ x z i ≠ y z i)) (by simp only [ne_eq]; fun_prop) ?_
  intro z i
  constructor
  · rintro (⟨h,rfl⟩|⟨h,e⟩)
    · simp [dl,h]
    · exact (dl_eq h e).symm
  · rintro rfl
    by_cases h : x z = y z
    · exact .inl ⟨h,by simp [dl,h]⟩
    · exact .inr ⟨fun _ a => eq_of_lt_dl a h,dl_spec h⟩

variable [StableOmega M] {s : Z → Finset (Pt M Λ)}

omit [WellFoundedLT Λ] [Nonempty Λ] in
@[fun_prop] theorem df_mono (ds : Df M s) : Df M (fun z => Mono (s z : Set (Pt M Λ))) := by
  simp only [Mono,Inc,Dec,Finset.mem_coe]
  fun_prop

@[fun_prop] theorem df_up (ds : Df M s) : Df M (fun z => Up (s z : Set (Pt M Λ))) := by
  simp only [Up,Finset.mem_coe]
  fun_prop

@[fun_prop] theorem df_down (ds : Df M s) : Df M (fun z => Down (s z : Set (Pt M Λ))) := by
  simp only [Down,Finset.mem_coe]
  fun_prop

theorem indexed_dl (ds : Df M s) : Indexed M (fun z => consec dl (s z).sort) :=
  (Indexed.sorted ds).consec (f := dl) (by fun_prop)

@[fun_prop] theorem df_delta (ds : Df M s) : Df M (fun z => delta (s z)) :=
  (indexed_dl ds).finset

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem indexed_eta (ds : Df M s) : Indexed M (fun z => eta (s z)) := by
  classical
  exact (Indexed.sorted ds).consec (f := fun x y => decide (lx y x)) (by fun_prop)

theorem indexed_zeta (ds : Df M s) : Indexed M (fun z => zeta (s z)) :=
  (indexed_dl ds).consec (f := fun a b => decide (b < a)) (by fun_prop)

omit [WellFoundedLT Λ] [Nonempty Λ] in
@[fun_prop] theorem df_K (b : List Bool) (ds : Df M s) : Df M (fun z => K b (s z)) :=
  (indexed_eta ds).word b

@[fun_prop] theorem df_P (b : List Bool) (ds : Df M s) : Df M (fun z => P b (s z)) :=
  (df_mono ds).and ((indexed_zeta ds).word b)

end
end Puente.Dlt
