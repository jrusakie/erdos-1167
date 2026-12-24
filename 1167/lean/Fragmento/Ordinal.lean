import Fragmento.Reflexion
import Fragmento.Segmento

/-! Identification of the internal natural numbers of the segment
and preservation of a strong limit from the segment to the ground
model. Below a member of the segment all initial ordinals needed
as test objects are present. -/
namespace Puente.Bounded.Slice.Segment
open Erdos1167.Certificate Erdos1167.FO.Controls OAI.PartitionConsistency Formula
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {Y : M}
local notation "E" => (SetModel.E (M := M))
local notation "R" => (rel Y)

variable (s : Segment k Y)
include s

theorem inductive_up {Z : El Y} (h : Inductive R Z) : IsInd Z.val := by
  obtain ⟨⟨a,ha,e⟩,g⟩ := h
  have v : a.val = emp := by
    refine set_ext fun z => iff_of_false ?_ (not_mem_emp z)
    exact fun p => e ⟨_,s.trans a.property p⟩ p
  refine ⟨v ▸ (show a.val ε Z.val from ha),fun x hx => ?_⟩
  let i : El Y := ⟨x,s.trans Z.property hx⟩
  obtain ⟨b,hb,l⟩ := g i hx
  have eq : b.val = suc x := by
    refine set_ext fun z => ?_
    rw [mem_suc]
    constructor
    · intro hz
      exact ((l ⟨z,s.trans b.property hz⟩).mp hz).imp id (congrArg Subtype.val)
    · rintro (w|rfl)
      · exact (l ⟨_,s.trans i.property w⟩).mpr (.inl w)
      exact (l i).mpr (.inr rfl)
  rwa [← eq]

def naturals (s : Segment k Y) : El Y := ⟨_,s.naturales⟩

theorem isOmega : IsOmega R s.naturals := by
  refine ⟨⟨⟨⟨_,s.trans s.naturales isInd_omega.1⟩,isInd_omega.1,fun _ => not_mem_emp _⟩,
    fun x hx => ?_⟩,fun Z h z hz => mem_omega.mp hz Z.val (s.inductive_up h)⟩
  exact ⟨⟨_,s.trans s.naturales (isInd_omega.2 _ hx)⟩,isInd_omega.2 _ hx,
    fun _ => mem_suc.trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩

theorem omega_eq {w : El Y} (h : IsOmega R w) : w.val = omega M := by
  exact incl.antisymm (s.closed.frame.sub.mp (h.2 _ s.isOmega.1)) (s.closed.frame.sub.mp (s.isOmega.2 _ h.1))

theorem below_in {K W : El Y} :
    (¬ Erdos1167.FO.Controls.Le R K W) ↔ Ic.card W.val < Ic.card K.val :=
  (not_congr s.closed.frame.le).trans below

theorem strong {B : El Y} (h : Local.Strong R B) : StrongLimit (Ic.card B.val) := by
  intro i l
  let v : El Y := ⟨i.set,s.ordinal (l.trans (s.size B.property))⟩
  obtain ⟨p,hp,e⟩ := h v (s.below_in.mpr ((Ic.card_set i).trans_lt l))
  have a := s.below_in.mp e
  rw [s.closed.frame.power.mp hp] at a
  exact a

theorem finite {i : Ic M} (e : i < k) {n : ℕ} (p : PartialSC i (i.tower n)) :
    Realize R Fin.elim0 (Finite.Degree n) := by
  let a : El Y := ⟨_,s.ordinal e⟩
  have d := (s.closed.layer a n).mpr ((degree_iff i p.1 n).mp p)
  have f : Realize R ![a,a] (Finite.layers n) := by
    rw [interpret]
    have w : Subtype.val ∘ (![a,a] : Fin 2 → El Y) = ![a.val,a.val] := by
      funext j
      fin_cases j <;> rfl
    rwa [w]
  have q : ¬ Erdos1167.FO.Controls.Le R a s.naturals := s.below_in.mpr
    (p.1.trans_eq (Ic.card_set i).symm)
  simp only [Finite.Degree,Realize,Formula.neg,realize_isOmega,realize_injects,realize_rename]
  refine ⟨a,s.naturals,?_,?_,?_⟩
  · simpa [Fin.snoc,Fin.castLT] using s.isOmega
  · simpa [Fin.snoc,Fin.castLT] using q
  · have eq : (Fin.snoc (Fin.snoc Fin.elim0 a) s.naturals : Fin 2 → El Y) ∘
        (![0,0] : Fin 2 → Fin 2) = ![a,a] := by funext j; fin_cases j <;> rfl
    rwa [eq]

end
end Puente.Bounded.Slice.Segment
