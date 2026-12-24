import Erdos1167.Basic

/-!
# Points of large cofinality, and preimages of finite sets

`HighCof L y`: every set of size `< #L` below `y` is bounded below `y`. `pull f v` is the preimage of a finite set `v` under a strictly increasing map `f`.
-/

open Cardinal Set
universe u
namespace Erdos1167

/-- Every set of size `< #L` below `y` is bounded below `y`. -/
def HighCof (L : Type u) {W : Type u} [LinearOrder W] (y : W) : Prop :=
  ∀ Z ⊆ Iio y, #Z < #L → ∃ w < y, ∀ z ∈ Z, z < w

variable {K : Type u} [LinearOrder K]

/-- The preimage of a finite subset of `K`. -/
noncomputable def pull {W : Type u} [LinearOrder W] (f : W ↪o K) (v : Finset K) : Finset W := v.preimage f f.injective.injOn

theorem pull_map {W : Type u} [LinearOrder W] (f : W ↪o K) (v : Finset W) : pull f (v.map f.toEmbedding) = v := by
  ext x; simp [pull]

theorem map_pull {W : Type u} [LinearOrder W] (f : W ↪o K) {v : Finset K} (hv : (v : Set K) ⊆ range f) :
    (pull f v).map f.toEmbedding = v := by
  ext x
  simp only [pull, Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hx
    obtain ⟨w, rfl⟩ := hv hx
    exact ⟨w, hx, rfl⟩

theorem pull_insert {W : Type u} [LinearOrder W] (f : W ↪o K) (w : W) (v : Finset K) :
    pull f (insert (f w) v) = insert w (pull f v) := by
  ext x; simp [pull]

end Erdos1167
