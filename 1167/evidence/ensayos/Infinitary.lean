import InfinitaryCombinatorics.Constructible.Transfer

/- Compare the unmodified internal proof with the native square interface. -/
set_option autoImplicit false
set_option pp.universes true
universe u
open Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Constructible.Universe
namespace TestIC

#check @InfinitaryCombinatorics.Jensen.Square.square_models
#print axioms InfinitaryCombinatorics.Jensen.Square.square_models
#check @InfinitaryCombinatorics.Jensen.Square.square_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.Square.square_in_L_derives
#check @InfinitaryCombinatorics.Constructible.Universe.square_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.square_in_L
#check @InfinitaryCombinatorics.Constructible.Universe.square_at_cardinal
#print axioms InfinitaryCombinatorics.Constructible.Universe.square_at_cardinal
#check @InfinitaryCombinatorics.Constructible.Universe.jensenSquare_of_successor
#print axioms InfinitaryCombinatorics.Constructible.Universe.jensenSquare_of_successor
#check @InfinitaryCombinatorics.Constructible.Universe.statement_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.statement_iff
#check @InfinitaryCombinatorics.Constructible.Universe.jensenSquare_of_all
#print axioms InfinitaryCombinatorics.Constructible.Universe.jensenSquare_of_all
#check @InfinitaryCombinatorics.Constructible.Universe.drop_of_not_square
#print axioms InfinitaryCombinatorics.Constructible.Universe.drop_of_not_square
#check @InfinitaryCombinatorics.JensenSquare.squareOn
#print axioms InfinitaryCombinatorics.JensenSquare.squareOn
#check @InfinitaryCombinatorics.jensenSquare_iff
#print axioms InfinitaryCombinatorics.jensenSquare_iff

theorem atSuccessor {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ)
    (hag : SuccessorInL κ.ord (Order.succ κ).ord) :
    SquareAtMost κ 1 ∧ SquareOn (Order.succ κ).ord.ToType := by
  have sq := jensenSquare_of_successor hinf hag
  exact ⟨jensenSquare_iff.mp sq, sq.squareOn hinf⟩

theorem allCase (h : AllConstructible.{u}) {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) :
    SquareAtMost κ 1 ∧ SquareOn (Order.succ κ).ord.ToType :=
  atSuccessor hinf (successor_of_all h κ)

theorem gap {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (n : ¬ JensenSquare κ) :
    (¬ SuccessorInL κ.ord (Order.succ κ).ord) ∧
    ∃ θ : Ordinal.{u}, κ.ord < θ ∧ θ < (Order.succ κ).ord ∧
      SuccessorInL κ.ord θ ∧ SquareInL κ.ord θ := by
  obtain ⟨θ, hl, hu, hs, hsQ, _⟩ := drop_of_not_square hinf n
  exact ⟨fun h => n (jensenSquare_of_successor hinf h), θ, hl, hu, hs, hsQ⟩

#check @atSuccessor
#print axioms atSuccessor
#check @allCase
#print axioms allCase
#check @gap
#print axioms gap

end TestIC
