import Erdos1167.Ground
import Erdos1167.MainV
import Erdos1167.MagidorExt
import Erdos1167.Solovay

/-!
# Theorem A: the three applications

`V₀ ⊆ V = V₀[g] ⊆ W = V[G]`. The theorems below are applied in `V` and in `W`; the theorems of `Ground.lean` are applied in `V₀`.
-/

open Cardinal Set
universe u
namespace Erdos1167

/-- The colours: `none` is the colour of the large homogeneous set, and there are countably many other colours. -/
abbrev Colour : Type u := Option (ULift.{u} ℕ)

theorem mk_colour : #Colour.{u} = ℵ₀ := by simp [Colour]

/-- **Applied in `V`**, for a given `mu`. -/
theorem theorem_V_of_mu {K L B : Type u} [LinearOrder K] [WellFoundedLT K] [LinearOrder L] [WellFoundedLT L] (E : CohenExtension K L B)
    (hsc : SupercompactUpTo (Order.succ (bethOmega #L)) L) (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    {μ : Cardinal.{u}} (h1 : 2 ^ (ℵ₀ : Cardinal.{u}) < μ) (h2 : μ < #L) :
    ∃ C : CoherentSeq L (Order.succ μ).ord.ToType, ∀ (o : Colour.{u}) (c : Finset K → PName (C.Cnd ⊤) Colour.{u}) (p₀ : C.Cnd ⊤),
      ∃ p ≤ p₀, Forces (L := L) c o p := by
  obtain ⟨hK⟩ := E.cohenClass hω.le hLi
  have hμ : ℵ₀ < μ := (cantor _).trans h1
  have hI : #(Order.succ μ).ord.ToType = Order.succ μ := mk_ord_toType _
  refine main_V hsc ((iterate_le_bethOmega #L 2).trans (Order.le_succ _)) hL hω hLi hLs ?_ (fun i => ?_) ?_ ?_ mk_colour.ge E.mk_le hK
  · rw [hI]
    exact isRegular_succ hμ.le
  · exact mk_Iio_lt i (by rw [hI, Ordinal.type_toType])
  · rw [hI]
    exact (Order.succ_le_of_lt (cantor μ)).trans_lt (hLs μ h2)
  · rw [hI, mk_colour]
    exact h1.trans (Order.lt_succ _)

/-- **Applied in `V`.** Let `lam = #L` be regular, uncountable, a strong limit, and supercompact up to `ℶ_ω(lam)⁺`, and let `V` contain a `CohenExtension K L B`.
Then there are at least `|K|` subsets of `lam`, and there are a cardinal `mu < lam` of cofinality `ω` with `2 ^ mu = mu⁺` and a coherent sequence `C` of length
`chi = mu⁺`, such that for every name `c` of a colouring of the triples of `K` and every colour `o` the conditions `p` of Magidor's forcing with `Forces c o p` are dense. -/
theorem theorem_V {K L B : Type u} [LinearOrder K] [WellFoundedLT K] [LinearOrder L] [WellFoundedLT L] (E : CohenExtension K L B)
    (hsc : SupercompactUpTo (Order.succ (bethOmega #L)) L) (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    #K ≤ 2 ^ #L ∧ ∃ μ : Cardinal.{u}, ℵ₀ < μ ∧ μ < #L ∧ μ.ord.cof = ℵ₀ ∧ 2 ^ μ = Order.succ μ ∧
      ∃ C : CoherentSeq L (Order.succ μ).ord.ToType,
        ∀ (o : Colour.{u}) (c : Finset K → PName (C.Cnd ⊤) Colour.{u}) (p₀ : C.Cnd ⊤), ∃ p ≤ p₀, Forces (L := L) c o p := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := hsc.exists_mu hL hω hLi hLs
  exact ⟨E.mk_le, μ, (cantor _).trans h1, h2, h3, h4, theorem_V_of_mu E hsc hL hω hLi hLs h1 h2⟩

end Erdos1167
