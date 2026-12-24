import Transfer.Main

/-!
# Controls for the forcing language

These theorems are not used in the proof. They show that `Closed.Forced` is not a trivial notion: for the forcing with one condition it is truth; no condition forces a formula
and its negation; and Cohen forcing forces a formula that is false in the ground model.
-/

open Cardinal Set
universe u
namespace Erdos1167
open Fm PName

/-- For the trivial forcing, `Forced` is `Holds`. -/
theorem forced_unit_iff (Φ : Closed.{u}) : Φ.Forced PUnit.{u+1} ↔ Φ.Holds := by
  let R : ∀ X S : Type u, Nm PUnit.{u+1} X S → (X → S) → Prop := fun X S c f => ∀ x, (c x).forces ⟨⟩ (f x)
  have key : ∀ {φ : Fm (Nm PUnit.{u+1})} {φ' : Fm Fn}, Rel R φ φ' → (φ.forced (fun _ _ c => c) ⟨⟩ ↔ φ'.holds) := by
    intro φ φ' h
    have hL : ∀ {X S : Type u} (f : X → S), ∃ c : Nm PUnit.{u+1} X S, R X S c f := fun f => ⟨fun x => check _ (f x), fun x => rfl⟩
    have hR : ∀ {X S : Type u} (c : Nm PUnit.{u+1} X S), ∃ f : X → S, R X S c f := fun c => by
      choose q hq s hs using fun x => (c x).dense ⟨⟩
      exact ⟨s, hs⟩
    induction h with
    | @eq X S c f x s h =>
      exact ⟨fun hv => (hv ⟨⟩ le_rfl _ (h x)), fun he => by
        have he : f x = s := he
        exact he ▸ val_of_forces (h x)⟩
    | chk a => exact Iff.rfl
    | and _ _ h1 h2 => exact and_congr h1 h2
    | or _ _ h1 h2 =>
      constructor
      · intro h
        obtain ⟨r, -, h⟩ := h ⟨⟩ le_rfl
        exact h.imp h1.1 h2.1
      · exact fun h q _ => ⟨⟨⟩, le_rfl, h.imp h1.2 h2.2⟩
    | imp _ _ h1 h2 => exact ⟨fun h a => h2.1 (h ⟨⟩ le_rfl (h1.2 a)), fun h q _ a => h2.2 (h (h1.1 a))⟩
    | all _ ih => exact forall_congr' ih
    | ex _ ih =>
      constructor
      · intro h
        obtain ⟨r, -, i, h⟩ := h ⟨⟩ le_rfl
        exact ⟨i, (ih i).1 h⟩
      · exact fun ⟨i, h⟩ q _ => ⟨⟨⟩, le_rfl, i, (ih i).2 h⟩
    | allF _ ih =>
      constructor
      · intro h f
        obtain ⟨c, hc⟩ := hL f
        exact (ih c f hc).1 (h c)
      · intro h c
        obtain ⟨f, hf⟩ := hR c
        exact (ih c f hf).2 (h f)
    | exF _ ih =>
      constructor
      · intro h
        obtain ⟨r, -, c, h⟩ := h ⟨⟩ le_rfl
        obtain ⟨f, hf⟩ := hR c
        exact ⟨f, (ih c f hf).1 h⟩
      · rintro ⟨f, h⟩ q _
        obtain ⟨c, hc⟩ := hL f
        exact ⟨⟨⟩, le_rfl, c, (ih c f hc).2 h⟩
  exact ⟨fun h => (key (Φ.uniform R)).1 (h ⟨⟩), fun h _ => (key (Φ.uniform R)).2 h⟩

/-- No condition forces a formula and its negation. -/
theorem not_forced_both {V : Type u → Type u → Type u} {P : Type u} [Preorder P] {nm : ∀ X S, V X S → X → PName P S} {φ : Fm V} {p : P}
    (h : φ.forced nm p) (h' : (neg φ).forced nm p) : False := h' p le_rfl h

/-- "there is a function `ℕ → 2` different from every function of the ground model" -/
def newF : Closed.{u} where
  fm V := exF fun f : V (ULift.{u} ℕ) Bit => all fun h : ULift.{u} ℕ → Bit.{u} => ex fun n : ULift.{u} ℕ => neg (eq f n (h n))
  uniform R := by uniform_tac

theorem newF_not_holds : ¬ (newF.{u}).Holds := fun ⟨f, h⟩ => (h f).elim fun _ hn => hn rfl

theorem newF_forced : (newF.{u}).Forced (Cond (ULift.{u} ℕ) #(ULift.{u} ℕ)) := by
  intro p
  have hL : ℵ₀ ≤ #(ULift.{u} ℕ) := by simp
  refine forced_exF_of (bitName (L := ULift.{u} ℕ) hL) fun h q hq => ?_
  obtain ⟨n, hn⟩ : ∃ n, n ∉ q.dom := by
    by_contra hcon
    push Not at hcon
    have h1 : q.dom = Set.univ := eq_univ_of_forall hcon
    have := q.small
    rw [h1, mk_univ] at this
    exact lt_irrefl _ this
  classical
  refine ⟨⟨insert n q.dom, ?_, fun b => if b = n then ¬ ((h n).down = true) else q.val b⟩, ⟨subset_insert _ _, fun b hb => ?_⟩, n, fun r hr hv => ?_⟩
  · exact mk_insert_le.trans_lt (add_lt_of_lt hL q.small (one_lt_aleph0.trans_le hL))
  · have : b ≠ n := fun he => hn (he ▸ hb)
    simp [this]
  · have h1 : r.Dec n ¬ ((h n).down = true) := ⟨hr.1 (mem_insert _ _), (hr.2 n (mem_insert _ _)).trans (by simp)⟩
    have h2 := hv r le_rfl ⟨!(h n).down⟩ (bitName_forces hL (by simpa using h1))
    rcases h3 : h n with ⟨b⟩
    rw [h3] at h2
    cases b <;> simp at h2

/-- In the system of `forced_PhiV` there are no frames of level `n ≥ 4`. The argument begins at level 3. -/
theorem fr_four_empty {c : Cardinal.{u}} (L : Type u) (n : ℕ) (hn : 4 ≤ n) : IsEmpty ((frameSystems (cohenW c 3) L (cohenW c 3) (cohenW c)).Fr n) := by
  refine ⟨fun σ => ?_⟩
  have h := mk_le_of_injective σ.1.1.injective
  have hlt : ∀ m, nu c m < nu c (m + 1) := fun m =>
    (cantor _).trans ((cantor _).trans ((cantor _).trans ((cantor _).trans (cantor _))))
  have h2 : nu c 3 < nu c n := (strictMono_nat_of_lt_succ hlt) (by omega)
  simp only [mk_ord_toType] at h
  exact absurd h (not_le.2 (Order.succ_lt_succ h2))

end Erdos1167
