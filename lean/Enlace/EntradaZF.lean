import Enlace.Entrada

/-!
The theory called ZF in YesMetaZFC uses Collection, while the
PartitionConsistency presentation uses functional Replacement.
The conversion uses Puente.collection (bounding witnesses by ranks).
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
variable {M : Type} [SetModel M] {n : ℕ}

theorem separate (r : Env (S M) n) (φ : UnarySchema n) (x : M) :
    ∃ B : M, ∀ a : M, a ε B ↔ a ε x ∧ φ.denote r a :=
  sep' (unary_df r φ) x

theorem collect (r : Env (S M) n) (φ : BinarySchema n) (x : M)
    (h : ∀ a : M, a ε x → ∃ b : M, φ.denote r a b) :
    ∃ B : M, ∀ a : M, a ε x → ∃ b : M, b ε B ∧ φ.denote r a b := by
  let R : El x → M → Prop := fun a b => φ.denote r a.val b
  have hr : Df M (fun z : El x × M => R z.1 z.2) :=
    (binary_df r φ).comp (f := fun z : El x × M => (z.1.val,z.2)) (by fun_prop)
  obtain ⟨B,hB⟩ := collection (R := R) hr
  refine ⟨B,fun a ha => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hB ⟨a,ha⟩ (h a ha)
  exact ⟨b,hb',hb⟩

theorem same (x y : M) : (S M).SameMembers x y ↔ x = y :=
  ⟨fun h => set_ext h,fun h => h ▸ fun _ => Iff.rfl⟩

/-- Every input model of the development gives a model of YesMeta ZF
on its *identical* carrier, with the same membership relation. -/
theorem input (M : Type) [SetModel M] : (S M).Models ZF := by
  refine ⟨extS, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq extS]
    exact (extS (M := M)).eq_of_same_members
  | emptySet => exact (Axioms.satisfies_emptySet_iff f).mpr exists_empty
  | pairing =>
    refine (Axioms.satisfies_pairing_iff f).mpr fun x y => ?_
    obtain ⟨u,hu⟩ := exists_pairing (M := M) x y
    exact ⟨u,fun z => (hu z).trans (or_congr (same z x).symm (same z y).symm)⟩
  | union => exact (Axioms.satisfies_union_iff f).mpr exists_union
  | powerSet => exact (Axioms.satisfies_powerSet_iff f).mpr exists_power
  | infinity =>
    obtain ⟨w,⟨z,hz,h0⟩,hs⟩ := exists_infinite (M := M)
    refine (Axioms.satisfies_infinity_iff f).mpr ⟨w,⟨z,h0,hz⟩,fun x hx => ?_⟩
    obtain ⟨y,hy,he⟩ := hs x hx
    exact ⟨y,fun z => (he z).trans (or_congr Iff.rfl (same z x).symm),hy⟩
  | foundation =>
    refine (Axioms.foundation_sat_iff_d f).mpr fun x hx => ?_
    obtain ⟨y,hy,m⟩ := foundation' (x := (x : M)) hx
    exact ⟨y,hy,fun z hz hzy => m z hzy hz⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ)).mpr
    intro b
    exact (Axioms.Schema.separation_sat_iff_d _ φ).mpr (separate _ φ)
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ)).mpr
    intro b
    exact (Axioms.Schema.collection_sat_iff_d _ φ).mpr (collect _ φ)

end Puente.Enlace
