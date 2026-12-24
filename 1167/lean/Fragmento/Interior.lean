import Fragmento.Absoluta

/-! Completeness, concentration, fineness, and normality with all
quantifiers restricted to a transitive frame with all individual subsets. -/
namespace Puente.Bounded.Slice.Frame
open Erdos1167.Certificate Erdos1167.FO.Controls
noncomputable section
variable {M : Type} [SetModel M] {Y : M} {f x y z K B P U : El Y}
local notation "E" => (SetModel.E (M := M))
local notation "R" => (rel Y)

theorem bounded {p q : El Y → Prop} {p' q' : M → Prop}
    (a : ∀ i, p i ↔ p' i.val) (b : ∀ u, p' u → u ε Y) (e : ∀ i, q i ↔ q' i.val) :
    (∀ i, p i → q i) ↔ ∀ u, p' u → q' u := by
  constructor
  · intro h u hu
    exact (e ⟨u,b _ hu⟩).mp (h _ ((a _).mpr hu))
  · exact fun h i l => (e i).mpr (h _ ((a i).mp l))

variable (c : Frame Y)
include c

theorem everyOver {p : El Y → Prop} {q : M → Prop} (e : ∀ i, p i ↔ q i.val) :
    (∀ i, R i x → p i) ↔ ∀ u, u ε x.val → q u :=
  bounded (fun _ => Iff.rfl) (fun _ h => c.trans x.property h) e

theorem someOver {p : El Y → Prop} {q : M → Prop} (e : ∀ i, p i ↔ q i.val) :
    (∃ i, R i x ∧ p i) ↔ ∃ u, u ε x.val ∧ q u :=
  ⟨fun ⟨i,h,l⟩ => ⟨_,h,(e i).mp l⟩,fun ⟨u,h,l⟩ => ⟨⟨u,c.trans x.property h⟩,h,(e _).mpr l⟩⟩

theorem everyOverSub {p : El Y → Prop} {q : M → Prop} (e : ∀ i, p i ↔ q i.val) :
    (∀ i, Sub R i x → p i) ↔ ∀ u, Sub E u x.val → q u :=
  bounded (fun _ => c.sub) (fun _ h => c.subset x.property h) e

theorem ultra : Internal.UltrafilterOn R P U ↔ Internal.UltrafilterOn E P.val U.val := by
  unfold Internal.UltrafilterOn
  refine and_congr Iff.rfl (and_congr (c.everyOver ?_) (and_congr (c.everyOver ?_)
    (and_congr (c.everyOver ?_) (c.everyOverSub ?_))))
  · intro i
    exact and_congr c.sub ⟨fun ⟨a,h⟩ => ⟨_,h⟩,fun ⟨a,h⟩ => ⟨⟨a,c.trans i.property h⟩,h⟩⟩
  · intro i
    simp only [← and_imp]
    exact bounded (p := fun j => Sub R i j ∧ Sub R j P)
      (p' := fun u => Sub E i.val u ∧ Sub E u P.val)
      (fun j => and_congr c.sub c.sub) (fun _ h => c.subset P.property h.2)
      (q := fun j => R j U) (q' := fun u => u ε U.val) (fun _ => Iff.rfl)
  · exact fun _ => c.everyOver fun _ => c.someOver fun _ => and_congr c.sub c.sub
  · exact fun _ => or_congr Iff.rfl (c.someOver fun _ => c.everyOver fun _ => Iff.rfl)

theorem normal :
    Internal.NormalFine R K B P U ↔ Internal.NormalFine E K.val B.val P.val U.val := by
  unfold Internal.NormalFine
  refine and_congr c.ultra (and_congr (c.everyOverSub ?_) (and_congr (c.someOver ?_)
    (and_congr (c.everyOver ?_) ?_)))
  · exact fun _ => imp_congr (not_congr c.le) (c.someOver fun _ => c.everyOver fun _ => c.sub)
  · exact fun _ => c.everyOver fun _ => not_congr c.le
  · exact fun _ => c.someOver fun _ => c.everyOver fun _ => Iff.rfl
  · refine bounded (fun _ => c.maps) (fun _ h => c.graph h) fun g =>
      c.someOver fun _ => c.everyOver fun _ => c.everyOver fun i => ?_
    exact bounded (fun _ => c.edge) (fun _ e => c.value e) fun _ => Iff.rfl

end
end Puente.Bounded.Slice.Frame

namespace Puente.Bounded.Slice.Closed
open Erdos1167.Certificate Erdos1167.FO.Controls
noncomputable section
variable {M : Type} [SetModel M] {Y : M} {K B P : El Y} (c : Closed Y)
local notation "E" => (SetModel.E (M := M))
local notation "R" => (rel Y)
include c

theorem measure_mem {Z : M} (h : Internal.UltrafilterOn E P.val Z) : Z ε Y := by
  refine c.subset (c.powers P.property) fun A hA => mem_pow.mpr ?_
  exact (h.2.1 _ hA).1

theorem onSet :
    (∃ U, Internal.NormalFine R K B P U) ↔ ∃ Z, Internal.NormalFine E K.val B.val P.val Z :=
  ⟨fun ⟨_,h⟩ => ⟨_,c.frame.normal.mp h⟩,
    fun ⟨Z,h⟩ => ⟨⟨Z,c.measure_mem (P := P) h.1⟩,c.frame.normal.mpr h⟩⟩

theorem measured :
    (∃ P, IsPow R P B ∧ ∃ U, Internal.NormalFine R K B P U) ↔
      Supports (Ic.card K.val) (El B.val) := by
  rw [realize_support]
  constructor
  · rintro ⟨p,hp,m⟩
    exact ⟨_,Reading.pow_iff.mpr (c.frame.power.mp hp),c.onSet.mp m⟩
  · rintro ⟨p,hp,m⟩
    rw [Reading.pow_iff] at hp
    subst p
    exact ⟨⟨pow B.val,c.powers B.property⟩,c.frame.power.mpr rfl,c.onSet.mpr m⟩

end
end Puente.Bounded.Slice.Closed
