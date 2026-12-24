import Certificado.Cuadrado

/-!
A short club at a singular initial ordinal and the indexing of arbitrary
clubs by their order types. All lifts are explicit to avoid comparing
a small ordinal with the type of a large subtype of On.
-/
open Set Cardinal
namespace Erdos1167.Certificate.Squares
open Textbook
universe u

/-- Adding the limit points below the endpoint costs at most one point
per old point. Send a limit to the first old point at or above it. -/
theorem points_bound {θ : Ordinal.{u}} {A : Set Ordinal.{u}}
    (h : ∀ i < θ, ∃ j ∈ A, i ≤ j) :
    #{i | i < θ ∧ LimOf i A} ≤ #A := by
  let B := {i | i < θ ∧ LimOf i A}
  have first : ∀ b : B, ∃ a : A, Minimal (fun x : A => b.1 ≤ x.1) a := by
    intro b
    obtain ⟨j,hj,hbj⟩ := h _ b.2.1
    exact exists_minimal_of_wellFoundedLT _ ⟨⟨j,hj⟩,hbj⟩
  choose f hf using first
  apply mk_le_of_injective (f := f)
  apply StrictMono.injective
  intro b c hbc
  obtain ⟨a,ha,hba,hac⟩ := c.2.2.2 b hbc
  exact lt_of_le_of_lt ((hf b).le (show b.1 ≤ (⟨a,ha⟩ : A).1 from hba.le))
    (show (⟨a,ha⟩ : A) < f c from hac.trans_le (hf c).1)

/-- The closure of a cofinal set is closed below the given endpoint. -/
theorem close_points {θ : Ordinal.{u}} {A : Set Ordinal.{u}} {i : Ordinal.{u}} (hi : i < θ)
    (h : LimOf i (A ∪ {j | j < θ ∧ LimOf j A})) :
    i ∈ A ∪ {j | j < θ ∧ LimOf j A} := by
  refine Or.inr ⟨hi,h.1,fun j hj => ?_⟩
  obtain ⟨k,hk,hjk,hki⟩ := h.2 j hj
  rcases hk with hk|hk
  · exact ⟨k,hk,hjk,hki⟩
  obtain ⟨m,hm,hjm,hmk⟩ := hk.2.2 j hjk
  exact ⟨m,hm,hjm,hmk.trans hki⟩

theorem short_club {κ : Cardinal.{u}} (hκ : Singular κ) :
    ∃ D : Set Ordinal.{u}, #D < Cardinal.lift.{u+1} κ ∧
      (∀ i < κ.ord, ∃ j ∈ D, i < j ∧ j < κ.ord) ∧
      ∀ i < κ.ord, LimOf i D → i ∈ D := by
  obtain ⟨f,hf⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord) rfl
  let A := range fun i => (f i).1
  have ha : #A < Cardinal.lift.{u+1} κ := by
    refine mk_range_le.trans_lt ?_
    rw [mk_Iio_ordinal, card_ord, Cardinal.lift_lt]
    exact hκ.2
  have co : ∀ i < κ.ord, ∃ j ∈ A, i ≤ j := by
    intro i hi
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := hf.isCofinal_range ⟨i,hi⟩
    exact ⟨_,⟨x,rfl⟩,hx⟩
  refine ⟨A ∪ {i | i < κ.ord ∧ LimOf i A},?_,?_,fun _ hi => close_points hi⟩
  · exact (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (by simpa using hκ.1)
      ha ((points_bound co).trans_lt ha))
  · intro i hi
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := co _ ((isSuccLimit_ord hκ.1).add_one_lt hi)
    exact ⟨_,Or.inl ⟨x,rfl⟩,(lt_add_one _).trans_le hx,(f x).2⟩

noncomputable section

def len (C : Set Ordinal.{u}) : Ordinal.{u+1} := Ordinal.type (α := C) (· < ·)
def rank (C : Set Ordinal.{u}) (x : Ordinal.{u}) : Ordinal.{u+1} := len (C ∩ Iio x)

variable {C A B : Set Ordinal.{u}} {x y : Ordinal.{u}}

theorem len_mono (h : A ⊆ B) : len A ≤ len B :=
  Ordinal.type_le_iff'.mpr
    ⟨RelEmbedding.ofMonotone (fun x => ⟨x.1,h x.2⟩) (fun _ _ hxy => hxy)⟩

theorem rank_eq (hx : x ∈ C) :
    rank C x = Ordinal.typein (α := C) (· < ·) (⟨x,hx⟩ : C) := by
  rw [← Ordinal.type_Iio_lt]
  apply le_antisymm
  · exact Ordinal.type_le_iff'.mpr
      ⟨RelEmbedding.ofMonotone (fun t => ⟨⟨t.1,t.2.1⟩,t.2.2⟩) (fun _ _ h => h)⟩
  · exact Ordinal.type_le_iff'.mpr
      ⟨RelEmbedding.ofMonotone (fun t => ⟨t.1.1,t.1.2,t.2⟩) (fun _ _ h => h)⟩

theorem rank_lt (hx : x ∈ C) : rank C x < len C := by
  rw [rank_eq hx]
  exact Ordinal.typein_lt_type (α := C) (· < ·) _

theorem rank_lt_iff (hx : x ∈ C) (hy : y ∈ C) : rank C x < rank C y ↔ x < y := by
  rw [rank_eq hx,rank_eq hy,Ordinal.typein_lt_typein]
  rfl

theorem rank_surj {i : Ordinal.{u+1}} (hi : i < len C) :
    ∃ x ∈ C, rank C x = i := by
  obtain ⟨x,hx⟩ := Ordinal.typein_surj (α := C) (· < ·) hi
  exact ⟨x,x.2,(rank_eq x.2).trans hx⟩

theorem rank_initial (h : x < y) : rank (C ∩ Iio y) x = rank C x := by
  unfold rank
  rw [inter_assoc, inter_eq_self_of_subset_right (Iio_subset_Iio h.le)]

end
end Erdos1167.Certificate.Squares
