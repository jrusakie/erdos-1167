import Erdos1167.MagidorInstance
import Erdos1167.Supercompact
import Erdos1167.Typical

/-!
# The theorem about the model `V`

`V` is an extension of the ground model by `kappa` Cohen subsets of `lam = #L`. What is used about `V`:
`lam` is supercompact up to some `ρ ≥ 2 ^ 2 ^ lam`, and there is a `CohenClass K L` (`cohenClass_of_holds` in `Transfer/Cohen.lean` obtains it from the formula `PhiV`).
Conclusion: there is a coherent sequence `C` such that Magidor's forcing `C.Cnd ⊤` forces the positive relation
`kappa → (lam + 1, (4)_Γ)³`, in the form of a statement about names.
-/

open Cardinal Set
universe u
namespace Erdos1167

/-- What a condition `p` has to say about the name `c` of a colouring of the triples of `K` with colours in `Γ`, so that the generic
extension contains a homogeneous set as required. Either `p` forces that a certain four-element set is homogeneous in a colour `n ≠ o`,
or there are `y : K` and a decreasing function `H` such that `p` forces: `⋃ {H q | q ∈ G} ∪ {y}` is homogeneous in the colour `o`,
`y` is its largest element, and its size is at least `#(Iio b)` for all `b : L`. -/
def Forces {K L Γ P : Type u} [LinearOrder K] [LinearOrder L] [Preorder P] (c : Finset K → PName P Γ) (o : Γ) (p : P) : Prop :=
  (∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧ ∀ t ⊆ s, t.card = 3 → (c t).Val p n) ∨
  (∃ (y : K) (H : P → Set K), (∀ q r, r ≤ q → H q ⊆ H r) ∧ (∀ q, ∀ x ∈ H q, x < y) ∧
    (∀ q ≤ p, ∀ t : Finset K, ↑t ⊆ insert y (H q) → t.card = 3 → (c t).Val q o) ∧
    (∀ q ≤ p, ∀ b : L, ∃ r ≤ q, #(Iio b) ≤ #(H r)))

/-- The positive relation for Magidor's forcing, from typical points. -/
theorem positive_relation_magidor {K L I Γ : Type u} [LinearOrder K] [WellFoundedLT K]
    [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I]
    (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (hI : (#I).IsRegular) (hIi : ∀ i : I, #(Iio i) < #I) (hIL : #I < #L)
    (hΓ : 2 ^ #Γ < #I) (hΓ0 : ℵ₀ ≤ #Γ) (C : CoherentSeq L I) (hTP : TypicalPoints K L)
    (o : Γ) (c : Finset K → PName (C.Cnd ⊤) Γ) (p₀ : C.Cnd ⊤) : ∃ p ≤ p₀, Forces (L := L) c o p := by
  have hI' : ℵ₀ < #I := hΓ0.trans_lt ((cantor _).trans hΓ)
  have : Nonempty I := mk_ne_zero_iff.1 (aleph0_pos.trans hI').ne'
  rcases positive_relation hL hLi hLs hI hIi hIL hΓ hΓ0 C.F C.F_complete C.F_normal
    (C.system hL.aleph0_le hLi hLs hI' hIi) hTP o c p₀ with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
  · exact ⟨p, hp, Or.inl h⟩
  · exact ⟨p, hp, Or.inr h⟩

/-- **The theorem about `V`.** -/
theorem main_V {K L I Γ : Type u} [LinearOrder K] [WellFoundedLT K]
    [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I]
    {ρ : Cardinal.{u}} (hsc : SupercompactUpTo ρ L) (hρ : 2 ^ (2 : Cardinal.{u}) ^ #L ≤ ρ) (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (hI : (#I).IsRegular) (hIi : ∀ i : I, #(Iio i) < #I) (hIL : #I < #L)
    (hΓ : 2 ^ #Γ < #I) (hΓ0 : ℵ₀ ≤ #Γ) (hKL : #K ≤ 2 ^ #L) (hK : CohenClass K L) :
    ∃ C : CoherentSeq L I, ∀ (o : Γ) (c : Finset K → PName (C.Cnd ⊤) Γ) (p₀ : C.Cnd ⊤),
      ∃ p ≤ p₀, Forces (L := L) c o p := by
  have : Nonempty I := mk_ne_zero_iff.1 (aleph0_pos.trans_le hI.aleph0_le).ne'
  obtain ⟨C⟩ := hsc.exists_coherentSeq ((cantor _).le.trans hρ) hL hω hLi hLs (hLs _ hIL) (I := I)
  exact ⟨C, positive_relation_magidor hL hLi hLs hI hIi hIL hΓ hΓ0 C
    (typicalPoints_of_cohenClass hL hω hLi (hsc.stronglyCompactOn ((power_le_power_left two_ne_zero hKL).trans hρ)) hK)⟩

end Erdos1167
