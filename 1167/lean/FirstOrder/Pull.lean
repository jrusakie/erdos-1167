import Transfer.Main

/-!
# From a preorder to a partial order with a largest element

The toolkit of `vendor/` works with a partial order that has a largest element. A closed formula of the language `Fm` that is forced by every condition of a nonempty preorder `P` is
also forced by every condition of the partial order `Topped P`: the quotient of `P` by `p ≤ q ≤ p`, with a new largest element.
-/

open Set
universe u
namespace Erdos1167.FO
open Fm PName

variable {P P' : Type u} [Preorder P] [Preorder P']

/-- `j` identifies `P` with a dense set of conditions of `P'` that is closed under extension. -/
structure DenseIn (j : P → P') : Prop where
  le_iff : ∀ {a b}, j a ≤ j b ↔ a ≤ b
  below : ∀ {a q}, q ≤ j a → ∃ b, q = j b
  dense : ∀ q, ∃ a, j a ≤ q

namespace DenseIn
variable {j : P → P'} (h : DenseIn j)
include h

/-- Corresponding names. -/
def _root_.Erdos1167.FO.Corr (j : P → P') (X S : Type u) (c : X → PName P S) (c' : X → PName P' S) : Prop :=
  ∀ x a s, (c x).forces a s ↔ (c' x).forces (j a) s

theorem exists_push {X S : Type u} (c : X → PName P S) : ∃ c', Corr j X S c c' := by
  refine ⟨fun x =>
    { forces := fun q s => ∃ a, q ≤ j a ∧ (c x).forces a s
      mono := fun hq ⟨a, h1, h2⟩ => ⟨a, hq.trans h1, h2⟩
      func := ?_
      dense := ?_ }, fun x a s => ⟨fun h1 => ⟨a, le_rfl, h1⟩, fun ⟨b, h1, h2⟩ => (c x).mono (h.le_iff.1 h1) h2⟩⟩
  · rintro q s s' ⟨a, h1, h2⟩ ⟨a', h1', h2'⟩
    obtain ⟨b, hb⟩ := h.dense q
    exact (c x).func ((c x).mono (h.le_iff.1 (hb.trans h1)) h2) ((c x).mono (h.le_iff.1 (hb.trans h1')) h2')
  · intro q
    obtain ⟨a, ha⟩ := h.dense q
    obtain ⟨b, hb, s, hs⟩ := (c x).dense a
    exact ⟨j b, (h.le_iff.2 hb).trans ha, s, b, le_rfl, hs⟩

theorem exists_pull {X S : Type u} (c' : X → PName P' S) : ∃ c, Corr j X S c c' := by
  refine ⟨fun x =>
    { forces := fun a s => (c' x).forces (j a) s
      mono := fun hq h1 => (c' x).mono (h.le_iff.2 hq) h1
      func := fun h1 h2 => (c' x).func h1 h2
      dense := ?_ }, fun x a s => Iff.rfl⟩
  intro a
  obtain ⟨q, hq, s, hs⟩ := (c' x).dense (j a)
  obtain ⟨b, rfl⟩ := h.below hq
  exact ⟨b, h.le_iff.1 hq, s, hs⟩

/-- Corresponding conditions force corresponding formulas. -/
theorem forced_iff {φ : Fm (Nm P)} {φ' : Fm (Nm P')} (hrel : Fm.Rel (Corr j) φ φ') :
    ∀ a, φ.forced (nmAll P) a ↔ φ'.forced (nmAll P') (j a) := by
  have hall : ∀ {A : P → Prop} {A' : P' → Prop}, (∀ a, A a ↔ A' (j a)) → ∀ a, (∀ b ≤ a, A b) ↔ ∀ q ≤ j a, A' q := by
    intro A A' hA a
    constructor
    · intro h1 q hq
      obtain ⟨b, rfl⟩ := h.below hq
      exact (hA b).1 (h1 b (h.le_iff.1 hq))
    · exact fun h1 b hb => (hA b).2 (h1 _ (h.le_iff.2 hb))
  have hex : ∀ {A : P → Prop} {A' : P' → Prop}, (∀ a, A a ↔ A' (j a)) → ∀ a, (∃ b ≤ a, A b) ↔ ∃ q ≤ j a, A' q := by
    intro A A' hA a
    constructor
    · exact fun ⟨b, hb, h1⟩ => ⟨j b, h.le_iff.2 hb, (hA b).1 h1⟩
    · rintro ⟨q, hq, h1⟩
      obtain ⟨b, rfl⟩ := h.below hq
      exact ⟨b, h.le_iff.1 hq, (hA b).2 h1⟩
  induction hrel with
  | @eq X S c c' x s hc =>
    intro a
    exact hall (A := fun b => ∀ s', (c x).forces b s' → s' = s) (A' := fun b => ∀ s', (c' x).forces b s' → s' = s)
      (fun b => forall_congr' fun s' => imp_congr_left (hc x b s')) a
  | chk _ => exact fun _ => Iff.rfl
  | and _ _ h1 h2 => exact fun a => and_congr (h1 a) (h2 a)
  | or _ _ h1 h2 => exact fun a => hall (fun b => hex (fun b' => or_congr (h1 b') (h2 b')) b) a
  | imp _ _ h1 h2 => exact fun a => hall (fun b => imp_congr (h1 b) (h2 b)) a
  | all _ ih => exact fun a => forall_congr' fun i => ih i a
  | ex _ ih => exact fun a => hall (fun b => hex (fun b' => exists_congr fun i => ih i b') b) a
  | allF _ ih =>
    intro a
    constructor
    · intro h1 f'
      obtain ⟨f, hf⟩ := h.exists_pull f'
      exact (ih f f' hf a).1 (h1 f)
    · intro h1 f
      obtain ⟨f', hf⟩ := h.exists_push f
      exact (ih f f' hf a).2 (h1 f')
  | exF _ ih =>
    refine fun a => hall (fun b => hex (fun b' => ?_) b) a
    constructor
    · rintro ⟨f, h1⟩
      obtain ⟨f', hf⟩ := h.exists_push f
      exact ⟨f', (ih f f' hf b').1 h1⟩
    · rintro ⟨f', h1⟩
      obtain ⟨f, hf⟩ := h.exists_pull f'
      exact ⟨f, (ih f f' hf b').2 h1⟩

theorem forced (Φ : Closed.{u}) (hΦ : Φ.Forced P) : Φ.Forced P' := by
  intro q
  refine forced_of_dense fun q' _ => ?_
  obtain ⟨a, ha⟩ := h.dense q'
  exact ⟨j a, ha, (h.forced_iff (Φ.uniform _) a).1 (hΦ a)⟩

end DenseIn

/-- The partial order that belongs to `P`, with a new largest element. -/
abbrev Topped (P : Type u) [Preorder P] : Type u := WithTop (Antisymmetrization P (· ≤ ·))

theorem denseIn_topped [Nonempty P] : DenseIn fun a : P => ((toAntisymmetrization (· ≤ ·) a : Antisymmetrization P (· ≤ ·)) : Topped P) where
  le_iff := by
    intro a b
    rw [WithTop.coe_le_coe, toAntisymmetrization_le_toAntisymmetrization_iff]
  below := by
    intro a q hq
    obtain ⟨q', rfl, -⟩ := WithTop.le_coe_iff.1 hq
    induction q' using Antisymmetrization.ind with
    | _ b => exact ⟨b, rfl⟩
  dense := by
    intro q
    induction q using WithTop.recTopCoe with
    | top => exact ⟨Classical.arbitrary P, le_top⟩
    | coe q =>
      induction q using Antisymmetrization.ind with
      | _ b => exact ⟨b, le_rfl⟩

/-- If `P` is not empty, a closed formula that is forced by every condition of `P` is forced by every condition of `Topped P`. -/
theorem forced_topped [Nonempty P] {Φ : Closed.{u}} (h : Φ.Forced P) : Φ.Forced (Topped P) := denseIn_topped.forced Φ h

end Erdos1167.FO
