import Erdos1167.Ground
import Erdos1167.MainV
import Erdos1167.MagidorExt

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
    (hsc : Supercompact L) (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    {μ : Cardinal.{u}} (h1 : 2 ^ (ℵ₀ : Cardinal.{u}) < μ) (h2 : μ < #L) :
    ∃ C : CoherentSeq L (Order.succ μ).ord.ToType, ∀ (o : Colour.{u}) (c : Finset K → PName (C.Cnd ⊤) Colour.{u}) (p₀ : C.Cnd ⊤),
      ∃ p ≤ p₀, Forces (L := L) c o p := by
  obtain ⟨hK⟩ := E.cohenClass hω.le hLi
  have hμ : ℵ₀ < μ := (cantor _).trans h1
  have hI : #(Order.succ μ).ord.ToType = Order.succ μ := mk_ord_toType _
  refine main_V hsc hL hω hLi hLs ?_ (fun i => ?_) ?_ ?_ mk_colour.ge hK
  · rw [hI]
    exact isRegular_succ hμ.le
  · rw [hI]
    exact mk_Iio_toType_ord_lt i
  · rw [hI]
    exact (Order.succ_le_of_lt (cantor μ)).trans_lt (hLs μ h2)
  · rw [hI, mk_colour]
    exact h1.trans (Order.lt_succ _)

end Erdos1167
