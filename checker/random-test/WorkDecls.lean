/-! Small types of the form (F1)-(F3) for the raw-semantics test. -/
set_option autoImplicit false
set_option inductive.autoPromoteIndices false
namespace W
-- large elimination, the field `y` is determined by the index
inductive P (a : Bool) : Bool → Prop where
  | mk (y : Bool) (h : y = a) : P a y
-- recursive, Acc-like
inductive R (r : Bool → Bool → Prop) : Bool → Prop where
  | mk (x : Bool) (h : ∀ y, r y x → R r y) : R r x
-- unit type with parameter, sort 1
structure T (a : Bool) : Type where
structure TP (p : Prop) : Prop where
-- structures
structure S1 (p : Prop) : Type where
  h : p
structure D : Type where
  b : Bool
  h : b = true
structure DP : Prop where
  h : True
  k : h = h
-- indexed family, sort 1
inductive V : Bool → Type where
  | t : V true
  | f (b : Bool) (h : b = false) : V b
inductive K (a : Bool) : Bool → Type where
  | mk : K a a
-- proposition whose proof may contain data
inductive Ex2 : Prop where
  | mk (b : Bool) (h : b = b) : Ex2
def idB (b : Bool) : Bool := b
noncomputable def not' (b : Bool) : Bool := Bool.rec true false b
def constT (_ : Bool) : Bool := true
def Al : Type := Bool
def AlP : Prop := True
def uu (_ : Bool) : Unit := ()
theorem tt : True := trivial
opaque op : Bool := true
end W

abbrev rr0 : Bool → Bool → Prop := fun a b => a = true ∧ b = false
theorem no1 : ∀ y, rr0 y true → W.R rr0 y := fun _ h => Bool.noConfusion h.2
theorem no2 : ∀ y, rr0 y false → W.R rr0 y := fun y h => h.1 ▸ W.R.mk true no1
