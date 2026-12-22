import Erdos1167.Magidor

/-!
# T4: pure decision for Magidor's forcing

The main result is `exists_pure`: if `α` carries a measure, `a < α` and `τ` is a name for an element of a set of size `< |α|`,
then there is one measure one set `B` such that densely many lower parts `w` below `a` decide `τ` together with `B`.
-/

open Cardinal Set
universe u
namespace Erdos1167

open PName

theorem PName.val_of_dense_val {P : Type u} [Preorder P] {S : Type u} {τ : PName P S} {p : P} {s : S}
    (h : ∀ v ≤ p, ∃ v' ≤ v, τ.Val v' s) : τ.Val p s := by
  intro v hv s' hs'
  obtain ⟨v', hv', h'⟩ := h v hv
  exact h' v' le_rfl s' (τ.mono hv' hs')

namespace CoherentSeq
variable {L I : Type u} [LinearOrder L] [LinearOrder I] {C : CoherentSeq L I}

/-! ### Cardinalities -/

theorem aleph0_le_card {α : WithTop L} (hm : ∃ i : I, (i : WithTop I) < C.O α) : ℵ₀ ≤ cardBelow α := by
  obtain ⟨i, hi⟩ := hm
  by_contra h
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (not_le.1 h)
  have h1 := C.strong hi
  have h2 := C.large hi
  rw [hn] at h1 h2
  rcases n with _ | n
  · exact absurd h2 (by simp)
  · have h3 := h1 (n : Cardinal.{u}) (by exact_mod_cast Nat.lt_succ_self n)
    have h4 : (2 : ℕ) ^ n < n + 1 := by exact_mod_cast h3
    exact absurd (Nat.lt_two_pow_self (n := n)) (by omega)

/-- A point that carries a measure is a cardinal. -/
theorem card_lt {α : WithTop L} (hm : ∃ i : I, (i : WithTop I) < C.O α) {c : L} (hc : (c : WithTop L) < α) :
    #(Iio c) < cardBelow α := by
  obtain ⟨i, hi⟩ := hm
  by_contra h
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 (not_lt.1 h)
  have : Nonempty {γ : L // (γ : WithTop L) < α} := ⟨⟨c, hc⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : Iio c → {γ : L // (γ : WithTop L) < α}, Function.Surjective g :=
    ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  classical
  let B : L → Set L := fun b => if hb : b < c then {γ | ((g ⟨b, hb⟩ : {γ : L // (γ : WithTop L) < α}) : L) < γ} else univ
  have h1 : ∀ b : L, (b : WithTop L) < α → B b ∈ C.U α i := by
    intro b _
    by_cases hb : b < c
    · simp only [B, hb, dite_true]
      exact C.tail hi _ (g ⟨b, hb⟩).2
    · simp only [B, hb, dite_false]; exact Filter.univ_mem
  have h2 : ∀ᶠ γ : L in (C.U α i : Filter L), (∀ b < γ, γ ∈ B b) ∧ c < γ ∧ (γ : WithTop L) < α := by
    filter_upwards [C.normal hi B h1, C.tail hi c hc, C.below hi] with γ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨γ, h3, h4, h5⟩ := h2.exists
  obtain ⟨⟨b, hb⟩, hbγ⟩ := hg ⟨γ, h5⟩
  have h6 := h3 b ((show b < c from hb).trans h4)
  have hb' : b < c := hb
  simp only [B, hb', dite_true, hbγ] at h6
  exact lt_irrefl _ (show γ < γ from h6)

theorem mk_cnd_le (a : L) : #(C.Cnd (a : WithTop L)) ≤ 2 ^ (#(Iio a) + #(Iio a)) := by
  have h : #(Set (Iio a ⊕ Iio a)) = 2 ^ (#(Iio a) + #(Iio a)) := by
    rw [Cardinal.mk_set, Cardinal.mk_sum, Cardinal.lift_id]
  rw [← h]
  refine Cardinal.mk_le_of_injective (f := fun p : C.Cnd (a : WithTop L) =>
    ({z | Sum.elim (fun γ : Iio a => (γ : L) ∈ p.s) (fun γ : Iio a => (γ : L) ∈ p.A) z} : Set (Iio a ⊕ Iio a))) ?_
  intro p q hpq
  have hlt : ∀ (r : C.Cnd (a : WithTop L)), ∀ γ ∈ r.A, γ < a := fun r γ hγ => WithTop.coe_lt_coe.1 (r.adm.lt γ hγ)
  have h1 : ∀ γ : Iio a, ((γ : L) ∈ p.s ↔ (γ : L) ∈ q.s) := fun γ => by
    have := congrArg (fun T => Sum.inl γ ∈ T) hpq
    simpa using this
  have h2 : ∀ γ : Iio a, ((γ : L) ∈ p.A ↔ (γ : L) ∈ q.A) := fun γ => by
    have := congrArg (fun T => Sum.inr γ ∈ T) hpq
    simpa using this
  apply Cnd.ext
  · ext γ
    exact ⟨fun h => (h1 ⟨γ, hlt p γ (p.adm.sub h)⟩).1 h, fun h => (h1 ⟨γ, hlt q γ (q.adm.sub h)⟩).2 h⟩
  · ext γ
    exact ⟨fun h => (h2 ⟨γ, hlt p γ h⟩).1 h, fun h => (h2 ⟨γ, hlt q γ h⟩).2 h⟩

theorem mk_cnd_lt {α : WithTop L} (hm : ∃ i : I, (i : WithTop I) < C.O α) {c : L} (hc : (c : WithTop L) < α) :
    #(C.Cnd (c : WithTop L)) < cardBelow α := by
  have h1 := card_lt hm hc
  have h2 := Cardinal.add_lt_of_lt (aleph0_le_card hm) h1 h1
  obtain ⟨i, hi⟩ := hm
  exact (mk_cnd_le c).trans_lt (C.strong hi _ h2)

/-! ### Stems -/

/-- The condition `w ⌢ ⟨a⟩ ⌢ X`. -/
def stem {α : WithTop L} {a : L} (ha : (a : WithTop L) < α) (w : C.Cnd (a : WithTop L)) {X : Set L}
    (hX : C.Big α X) : C.Cnd α := join ha w (C.top a ha X hX) top_gt

theorem le_stem_iff {α : WithTop L} {a : L} {ha : (a : WithTop L) < α} {w : C.Cnd (a : WithTop L)}
    {X : Set L} {hX : C.Big α X} {p : C.Cnd α} :
    p ≤ stem ha w hX ↔ (∃ h : a ∈ p.s, p.low a h ≤ w) ∧
      ∀ γ ∈ p.A, a < γ → γ ∈ X ∧ (C.o γ : WithTop I) < C.O α := by
  rw [stem, le_join_iff]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨⟨h, h1⟩, fun γ hγ haγ => ⟨(le_top_iff.1 h2 γ ⟨hγ, haγ⟩).1, (le_top_iff.1 h2 γ ⟨hγ, haγ⟩).2.2⟩⟩
  · rintro ⟨⟨h, h1⟩, h2⟩
    exact ⟨h, h1, le_top_iff.2 fun γ hγ => ⟨(h2 γ hγ.1 hγ.2).1, hγ.2, (h2 γ hγ.1 hγ.2).2⟩⟩

theorem mem_stem {α : WithTop L} {a : L} {ha : (a : WithTop L) < α} {w : C.Cnd (a : WithTop L)}
    {X : Set L} {hX : C.Big α X} : a ∈ (stem ha w hX).s := mem_join

theorem stem_mono {α : WithTop L} {a : L} {ha : (a : WithTop L) < α} {w w' : C.Cnd (a : WithTop L)}
    {X X' : Set L} {hX : C.Big α X} {hX' : C.Big α X'} (hw : w' ≤ w) (h : ∀ γ ∈ X', a < γ → γ ∈ X) :
    stem ha w' hX' ≤ stem ha w hX :=
  join_mono hw (le_top_iff.2 fun γ hγ => ⟨h γ hγ.1 hγ.2.1, hγ.2.1, hγ.2.2.2⟩)

/-- If `t` is the largest point of `v`, then `v` is given by the stem below `t` and the measure one set. -/
theorem stem_low_le {α : WithTop L} {v : C.Cnd α} {t : L} (ht : t ∈ v.s) (hmax : ∀ b ∈ v.s, b ≤ t) :
    stem (Cnd.lt_of_mem ht) (v.low t ht) v.adm.big ≤ v := by
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases (hmax b hb).eq_or_lt with rfl | hlt
    · exact mem_stem
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hb, hlt⟩))
  · rintro γ (rfl | hγ | hγ)
    · exact v.adm.sub ht
    · exact hγ.1
    · exact hγ.1

variable {S : Type u}

/-- `w ⌢ B` decides the value `s` of `τ`, for some measure one set `B`. -/
def Dcd {α : WithTop L} (τ : PName (C.Cnd α) S) (a : L) (w : C.Cnd (a : WithTop L)) (s : S) : Prop :=
  ∃ (ha : (a : WithTop L) < α) (B : Set L) (hB : C.Big α B), τ.Val (stem ha w hB) s

theorem Dcd.mono {α : WithTop L} {τ : PName (C.Cnd α) S} {a : L} {w w' : C.Cnd (a : WithTop L)} {s : S}
    (h : Dcd τ a w s) (hw : w' ≤ w) : Dcd τ a w' s := by
  obtain ⟨ha, B, hB, h⟩ := h
  exact ⟨ha, B, hB, h.mono (stem_mono hw fun γ hγ _ => hγ)⟩

theorem Dcd.unique {α : WithTop L} {τ : PName (C.Cnd α) S} {a : L} {w : C.Cnd (a : WithTop L)} {s s' : S}
    (h : Dcd τ a w s) (h' : Dcd τ a w s') : s = s' := by
  obtain ⟨ha, B, hB, h⟩ := h
  obtain ⟨_, B', hB', h'⟩ := h'
  exact (h.mono (stem_mono le_rfl fun γ hγ _ => hγ.1 : stem ha w (hB.inter hB') ≤ _)).unique
    (h'.mono (stem_mono le_rfl fun γ hγ _ => hγ.2))

/-- One measure one set works for all stems. -/
theorem exists_uniform {α : WithTop L} (hm : ∃ i : I, (i : WithTop I) < C.O α) (τ : PName (C.Cnd α) S) :
    ∃ (A : Set L) (hA : C.Big α A), ∀ (a : L) (ha : (a : WithTop L) < α) (w : C.Cnd (a : WithTop L)) (s : S),
      Dcd τ a w s → τ.Val (stem ha w hA) s := by
  classical
  have h1 : ∀ (a : L) (w : C.Cnd (a : WithTop L)), ∃ B : Set L, C.Big α B ∧
      ∀ (ha : (a : WithTop L) < α) (hB : C.Big α B) (s : S), Dcd τ a w s → τ.Val (stem ha w hB) s := by
    intro a w
    by_cases h : ∃ s, Dcd τ a w s
    · obtain ⟨s, hs⟩ := h
      obtain ⟨ha, B, hB, h⟩ := id hs
      refine ⟨B, hB, fun _ _ s' hs' => ?_⟩
      rw [← hs.unique hs']; exact h
    · exact ⟨univ, fun i _ => Filter.univ_mem, fun _ _ s hs => absurd ⟨s, hs⟩ h⟩
  choose B hB hBv using h1
  let B' : L → Set L := fun a => ⋂ w : C.Cnd (a : WithTop L), B a w
  have hB' : ∀ a : L, (a : WithTop L) < α → C.Big α (B' a) := fun a ha =>
    big_iInter (fun _ => mk_cnd_lt hm ha) fun w => hB a w
  refine ⟨{γ | ∀ b < γ, γ ∈ B' b}, big_diag hB', fun a ha w s hs => ?_⟩
  refine (hBv a w ha (hB a w) s hs).mono (stem_mono le_rfl fun γ hγ haγ => ?_)
  exact mem_iInter.1 (hγ a haγ) w

/-- A point of `v.A` between `c` and a point `γ` of `v` has order less than `ξ`, if the points of `v` between `c` and `γ`
have order less than `ξ` and `γ` has order `ξ`. -/
theorem o_lt_of_between {α : WithTop L} {v : C.Cnd α} {c γ : L} {ξ : I} (hγ : γ ∈ v.s) (hγξ : C.o γ = ξ)
    (h : ∀ b ∈ v.s, c < b → b < γ → C.o b < ξ) {δ : L} (hδ : δ ∈ v.A) (hcδ : c < δ) (hδγ : δ < γ) : C.o δ < ξ := by
  by_cases hs : δ ∈ v.s
  · exact h δ hs hcδ hδγ
  obtain ⟨β, ⟨h1, h2, h3⟩, h4⟩ := v.adm.ord δ hδ hs
  have hβ := h3 γ hγ hδγ
  rcases h1 with rfl | ⟨b, hb, rfl⟩
  · exact absurd (Cnd.lt_of_mem hγ) (not_lt.2 hβ)
  · have h5 : C.o δ < C.o b := by simpa [CoherentSeq.O] using h4
    rcases (WithTop.coe_le_coe.1 hβ).eq_or_lt with rfl | hlt
    · rwa [hγξ] at h5
    · exact h5.trans (h b hb (hcδ.trans (WithTop.coe_lt_coe.1 h2)) hlt)

/-- Extend `v` by a point `γ ∈ H` of order `ξ`, below `t` and above the points of `v` that are below `t`. -/
theorem exists_add {α : WithTop L} (v : C.Cnd α) {t : WithTop L} (ht : t = α ∨ ∃ b ∈ v.s, t = (b : WithTop L))
    {ξ : I} (hξ : (ξ : WithTop I) < C.O t) {H : Set L} (hH : H ∈ C.U t ξ) {c : L} (hc : c ∈ v.s)
    (hct : (c : WithTop L) < t) :
    ∃ v' ≤ v, ∃ γ ∈ v'.s, γ ∈ H ∧ c < γ ∧ (γ : WithTop L) < t ∧ C.o γ = ξ ∧
      ∀ b ∈ v'.s, b < γ → b ∈ v.s ∧ (b : WithTop L) < t := by
  classical
  let T : Finset L := v.s.filter fun b : L => (b : WithTop L) < t
  have hT : T.Nonempty := ⟨c, Finset.mem_filter.2 ⟨hc, hct⟩⟩
  have hm : ((T.max' hT : L) : WithTop L) < t := (Finset.mem_filter.1 (T.max'_mem hT)).2
  have hA := v.adm.big'' ht
  have h1 : ∀ᶠ γ : L in (C.U t ξ : Filter L), γ ∈ v.A ∧ γ ∈ H ∧ T.max' hT < γ ∧ (γ : WithTop L) < t ∧ C.o γ = ξ ∧
      C.Big (γ : WithTop L) v.A := by
    filter_upwards [hA ξ hξ, hH, C.tail hξ _ hm, C.below hξ, C.order hξ, hA.reflect ξ hξ] with γ h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨γ, hγA, hγH, hγm, hγt, hγξ, hγb⟩ := h1.exists
  refine ⟨v.add γ hγA hγb, Cnd.add_le, γ, Cnd.mem_add, hγH,
    (T.le_max' c (Finset.mem_filter.2 ⟨hc, hct⟩)).trans_lt hγm, hγt, hγξ, ?_⟩
  intro b hb hbγ
  change b ∈ insert γ v.s at hb
  rw [Finset.mem_insert] at hb
  rcases hb with rfl | hb
  · exact absurd hbγ (lt_irrefl _)
  · exact ⟨hb, (WithTop.coe_lt_coe.2 hbγ).trans hγt⟩

/-- Some pure extension of `w` to the point `γ` decides `τ`. -/
def PExt {α : WithTop L} (τ : PName (C.Cnd α) S) (c : L) (w : C.Cnd (c : WithTop L)) (γ : L) (s : S) : Prop :=
  ∃ (h : (c : WithTop L) < (γ : WithTop L)) (A : Set L) (hA : C.Big (γ : WithTop L) A), Dcd τ γ (stem h w hA) s

/-- **The main step.** If for almost all points `γ` of order `ξ` some pure extension of `w` to `γ` decides `τ`, then `w`
decides `τ` together with a measure one set. -/
theorem dcd_of_pext {α : WithTop L} {ξ : I} (hξ : (ξ : WithTop I) < C.O α) (hS : #S < cardBelow α)
    (τ : PName (C.Cnd α) S) {c : L} (hc : (c : WithTop L) < α) (w : C.Cnd (c : WithTop L))
    (h : {γ | ∃ s, PExt τ c w γ s} ∈ C.U α ξ) : ∃ s, Dcd τ c w s := by
  classical
  obtain ⟨A₀, hA₀, hu⟩ := exists_uniform ⟨ξ, hξ⟩ τ
  obtain ⟨-, s₀, -⟩ := (C.U α ξ).nonempty_of_mem h
  have h1 : ∀ γ, ∃ (A : Set L) (s : S), (∃ s, PExt τ c w γ s) →
      ∃ (h : (c : WithTop L) < (γ : WithTop L)) (hA : C.Big (γ : WithTop L) A), Dcd τ γ (stem h w hA) s := by
    intro γ
    by_cases hγ : ∃ s, PExt τ c w γ s
    · obtain ⟨s, h, A, hA, hD⟩ := hγ
      exact ⟨A, s, fun _ => ⟨h, hA, hD⟩⟩
    · exact ⟨∅, s₀, fun h => absurd h hγ⟩
  choose A' s' hAs using h1
  have hcomp := C.complete hξ
  -- the decided value is constant
  obtain ⟨s, hs⟩ : ∃ s, ∀ᶠ γ in (C.U α ξ : Filter L), s' γ = s := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ᶠ γ in (C.U α ξ : Filter L), ∀ s, ¬ s' γ = s :=
      (Filter.eventually_cardinal_forall hS).2 fun s => hcon s
    obtain ⟨γ, hγ⟩ := h2.exists
    exact hγ _ rfl
  -- the set represented by `γ ↦ A' γ`
  let As : Set L := {δ | ∀ᶠ γ in (C.U α ξ : Filter L), δ ∈ A' γ}
  have hn : ∀ᶠ γ in (C.U α ξ : Filter L), ∀ δ < γ, (δ ∈ As ↔ δ ∈ A' γ) := by
    refine C.normal hξ (fun δ => {γ | δ ∈ As ↔ δ ∈ A' γ}) fun δ _ => ?_
    by_cases hδ : δ ∈ As
    · filter_upwards [show ∀ᶠ γ in (C.U α ξ : Filter L), δ ∈ A' γ from hδ] with γ hγ
      exact ⟨fun _ => hγ, fun _ => hδ⟩
    · filter_upwards [Ultrafilter.eventually_not.2 (show ¬ ∀ᶠ γ in (C.U α ξ : Filter L), δ ∈ A' γ from hδ)] with γ hγ
      exact ⟨fun h => absurd h hδ, fun h => absurd h hγ⟩
  let H : Set L := {γ | (∃ s, PExt τ c w γ s) ∧ (γ : WithTop L) < α ∧ C.o γ = ξ ∧ s' γ = s ∧ ∀ δ < γ, (δ ∈ As ↔ δ ∈ A' γ)}
  have hH : H ∈ C.U α ξ := by
    filter_upwards [h, C.below hξ, C.order hξ, hs, hn] with γ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  let B : Set L := {δ | δ ∈ A₀ ∧ (C.o δ < ξ → δ ∈ As) ∧ (C.o δ = ξ → δ ∈ H) ∧ (ξ < C.o δ → H ∈ C.U (δ : WithTop L) ξ)}
  have hB : C.Big α B := by
    intro j hj
    rcases lt_trichotomy j ξ with hjξ | rfl | hjξ
    · have h2 : As ∈ C.U α j := by
        refine (C.coherent hjξ hξ As).2 ?_
        filter_upwards [hH] with γ hγ
        obtain ⟨hcγ, hA, -⟩ := hAs γ hγ.1
        have hj' : (j : WithTop I) < C.O (γ : WithTop L) := by
          change (j : WithTop I) < ((C.o γ : I) : WithTop I)
          rw [hγ.2.2.1]; exact WithTop.coe_lt_coe.2 hjξ
        filter_upwards [hA j hj', C.below hj'] with δ h3 h4
        exact (hγ.2.2.2.2 δ (WithTop.coe_lt_coe.1 h4)).2 h3
      filter_upwards [hA₀ j hj, h2, C.order hj] with δ h3 h4 h5
      change C.o δ = j at h5
      exact ⟨h3, fun _ => h4, fun h => absurd (h5.symm.trans h) hjξ.ne, fun h => absurd (h5 ▸ h) hjξ.asymm⟩
    · filter_upwards [hA₀ j hj, hH, C.order hj] with δ h3 h4 h5
      change C.o δ = j at h5
      exact ⟨h3, fun h => absurd h5 h.ne, fun _ => h4, fun h => absurd h5 h.ne'⟩
    · filter_upwards [hA₀ j hj, (C.coherent hjξ hj H).1 hH, C.order hj] with δ h3 h4 h5
      change C.o δ = j at h5
      exact ⟨h3, fun h => absurd (h5 ▸ h) hjξ.asymm, fun h => absurd (h5.symm.trans h) hjξ.ne', fun _ => h4⟩
  refine ⟨s, hc, B, hB, val_of_dense_val fun v hv => ?_⟩
  obtain ⟨⟨hcv, hlow⟩, hup⟩ := le_stem_iff.1 hv
  -- after extending `v`, its first point of order `≥ ξ` above `c` is in `H`
  obtain ⟨v', hv', γ, hγ, hγH, hcγ, hsm⟩ : ∃ v' ≤ v, ∃ γ ∈ v'.s, γ ∈ H ∧ c < γ ∧
      ∀ b ∈ v'.s, c < b → b < γ → C.o b < ξ := by
    by_cases hT : ∃ δ ∈ v.s, c < δ ∧ ξ ≤ C.o δ
    · let T := v.s.filter fun δ => c < δ ∧ ξ ≤ C.o δ
      have hTn : T.Nonempty := by
        obtain ⟨δ, h1, h2⟩ := hT
        exact ⟨δ, Finset.mem_filter.2 ⟨h1, h2⟩⟩
      obtain ⟨hδs, hcδ, hξδ⟩ := Finset.mem_filter.1 (T.min'_mem hTn)
      have hmin : ∀ b ∈ v.s, c < b → b < T.min' hTn → C.o b < ξ := fun b hb hcb hbδ => by
        by_contra hcon
        exact absurd (T.min'_le b (Finset.mem_filter.2 ⟨hb, hcb, not_lt.1 hcon⟩)) (not_le.2 hbδ)
      obtain ⟨hδB, -⟩ := hup _ (v.adm.sub hδs) hcδ
      rcases hξδ.eq_or_lt with heq | hlt
      · exact ⟨v, le_rfl, T.min' hTn, hδs, hδB.2.2.1 heq.symm, hcδ, hmin⟩
      · obtain ⟨v', hv', γ, h1, h2, h3, h4, -, h5⟩ := exists_add v (t := ((T.min' hTn : L) : WithTop L)) (Or.inr ⟨_, hδs, rfl⟩)
          (show (ξ : WithTop I) < ((C.o (T.min' hTn) : I) : WithTop I) from WithTop.coe_lt_coe.2 hlt) (hδB.2.2.2 hlt) hcv
          (WithTop.coe_lt_coe.2 hcδ)
        exact ⟨v', hv', γ, h1, h2, h3, fun b hb hcb hbγ => hmin b (h5 b hb hbγ).1 hcb (WithTop.coe_lt_coe.1 (h5 b hb hbγ).2)⟩
    · push Not at hT
      obtain ⟨v', hv', γ, h1, h2, h3, -, -, h5⟩ := exists_add v (t := α) (Or.inl rfl) hξ hH hcv hc
      exact ⟨v', hv', γ, h1, h2, h3, fun b hb hcb hbγ => hT b (h5 b hb hbγ).1 hcb⟩
  obtain ⟨hPE, hγα, hγξ, hγs, hγA⟩ := hγH
  obtain ⟨h2, hA, hD⟩ := hAs γ hPE
  rw [hγs] at hD
  refine ⟨v', hv', (hu γ hγα _ s hD).mono ?_⟩
  refine le_stem_iff.2 ⟨⟨hγ, le_stem_iff.2 ⟨⟨Finset.mem_filter.2 ⟨hv'.1 hcv, hcγ⟩, ?_⟩, ?_⟩⟩, ?_⟩
  · refine le_trans ⟨?_, ?_⟩ hlow
    · intro b hb
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hv'.1 h3, h4.trans hcγ⟩, h4⟩
    · exact fun δ hδ => ⟨hv'.2 hδ.1.1, hδ.2⟩
  · intro δ hδ hcδ
    have h3 : C.o δ < ξ := o_lt_of_between hγ hγξ hsm hδ.1 hcδ hδ.2
    refine ⟨(hγA δ hδ.2).1 ((hup δ (hv'.2 hδ.1) hcδ).1.2.1 h3), ?_⟩
    change (C.o δ : WithTop I) < ((C.o γ : I) : WithTop I)
    rw [hγξ]; exact WithTop.coe_lt_coe.2 h3
  · intro δ hδ hγδ
    obtain ⟨h3, h4⟩ := hup δ (hv'.2 hδ) (hcγ.trans hγδ)
    exact ⟨h3.1, h4⟩

/-- **Pure decision.** One measure one set `B` decides `τ` together with densely many stems. -/
theorem exists_pure [WellFoundedLT L] {α : WithTop L} (hm : ∃ i : I, (i : WithTop I) < C.O α)
    (hS : #S < cardBelow α) (τ : PName (C.Cnd α) S) :
    ∃ (B : Set L) (hB : C.Big α B), ∀ (a : L) (ha : (a : WithTop L) < α) (r : C.Cnd (a : WithTop L)),
      ∃ r' ≤ r, ∃ s, τ.Val (stem ha r' hB) s := by
  classical
  obtain ⟨A₀, hA₀, hu⟩ := exists_uniform hm τ
  refine ⟨A₀, hA₀, fun a ha r => ?_⟩
  by_contra hcon
  have hr : ∀ r' ≤ r, ∀ s, ¬ Dcd τ a r' s := fun r' hr' s hs => hcon ⟨r', hr', s, hu a ha r' s hs⟩
  -- a stem that decides nothing has almost no pure extension that decides something
  let N : L → Set L := fun c => ⋂ w : C.Cnd (c : WithTop L), {γ | (∀ s, ¬ Dcd τ c w s) → ¬ ∃ s, PExt τ c w γ s}
  have hN : ∀ c : L, (c : WithTop L) < α → C.Big α (N c) := by
    intro c hc
    refine big_iInter (fun _ => mk_cnd_lt hm hc) fun w ξ hξ => ?_
    by_cases hw : ∀ s, ¬ Dcd τ c w s
    · have h1 : {γ | ∃ s, PExt τ c w γ s} ∉ C.U α ξ := fun h => by
        obtain ⟨s, hs⟩ := dcd_of_pext hξ hS τ hc w h
        exact hw s hs
      filter_upwards [Ultrafilter.eventually_not.2 (show ¬ ∀ᶠ γ in (C.U α ξ : Filter L), ∃ s, PExt τ c w γ s from h1)] with γ hγ
      exact fun _ => hγ
    · exact Filter.univ_mem' fun γ h => absurd h hw
  obtain ⟨v, hv, s, hs⟩ := τ.exists_val (stem ha r (big_diag hN))
  obtain ⟨⟨hav, hlow⟩, hup⟩ := le_stem_iff.1 hv
  have key : ∀ t : L, a ≤ t → ∀ ht : t ∈ v.s, ∀ s, ¬ Dcd τ t (v.low t ht) s := by
    intro t
    induction t using WellFoundedLT.induction with
    | ind t IH =>
      intro hat ht s hD
      rcases hat.eq_or_lt with rfl | hat
      · exact hr _ hlow s hD
      let T := v.s.filter (· < t)
      have hT : T.Nonempty := ⟨a, Finset.mem_filter.2 ⟨hav, hat⟩⟩
      obtain ⟨hcs, hct⟩ := Finset.mem_filter.1 (T.max'_mem hT)
      have hac : a ≤ T.max' hT := T.le_max' a (Finset.mem_filter.2 ⟨hav, hat⟩)
      have h1 := (hup t (v.adm.sub ht) hat).1 _ hct
      refine mem_iInter.1 h1 (v.low _ hcs) (IH _ hct hac hcs) ⟨s, WithTop.coe_lt_coe.2 hct, v.A, v.adm.big' t ht, hD.mono ⟨?_, ?_⟩⟩
      · intro b hb
        rcases (T.le_max' b hb).eq_or_lt with h2 | h2
        · rw [h2]; exact mem_stem
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, h2⟩))
      · rintro γ (rfl | hγ | hγ)
        · exact ⟨v.adm.sub hcs, hct⟩
        · exact ⟨hγ.1, hγ.2.trans hct⟩
        · exact ⟨hγ.1, WithTop.coe_lt_coe.1 hγ.2.2.1⟩
  have hvn : v.s.Nonempty := ⟨a, hav⟩
  exact key (v.s.max' hvn) (v.s.le_max' a hav) (v.s.max'_mem hvn) s
    ⟨_, v.A, v.adm.big, hs.mono (stem_low_le (v.s.max'_mem hvn) fun b hb => v.s.le_max' b hb)⟩

/-- `join (low) (up)` gives back the condition. -/
theorem join_low_up_le {α : WithTop L} (p : C.Cnd α) {a : L} (ha : a ∈ p.s) {q : C.Cnd (a : WithTop L)}
    (hq : q ≤ p.low a ha) {u : C.Cnd α} {hu : ∀ γ ∈ u.A, a < γ} (h : u ≤ p.up a (Cnd.lt_of_mem ha)) :
    join (Cnd.lt_of_mem ha) q u hu ≤ p := by
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases lt_trichotomy b a with hlt | rfl | hlt
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hq.1 (Finset.mem_filter.2 ⟨hb, hlt⟩)))
    · exact mem_join
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (h.1 (Finset.mem_filter.2 ⟨hb, hlt⟩)))
  · rintro γ (rfl | hγ | hγ)
    · exact p.adm.sub ha
    · exact (hq.2 hγ).1
    · exact (h.2 hγ).1

/-- Names that are decided by lower parts together with a fixed upper part `u` are names for the forcing below `a`. -/
theorem decide_low {J : Type u} {α : WithTop L} {a : L} {ha : (a : WithTop L) < α} {u : C.Cnd α}
    {hu : ∀ γ ∈ u.A, a < γ} (τ : J → PName (C.Cnd α) S)
    (hd : ∀ i q, ∃ q' ≤ q, ∃ s, (τ i).Val (join ha q' u hu) s)
    (IH : ∀ (T : J → PName (C.Cnd (a : WithTop L)) S) q, ∃ q' ≤ q, ∀ i, ∃ s, (T i).Val q' s)
    (q : C.Cnd (a : WithTop L)) : ∃ q' ≤ q, ∀ i, ∃ s, (τ i).Val (join ha q' u hu) s := by
  let T : J → PName (C.Cnd (a : WithTop L)) S := fun i =>
    { forces := fun q s => (τ i).Val (join ha q u hu) s
      mono := fun h hs => hs.mono (join_mono h le_rfl)
      func := fun h h' => h.unique h'
      dense := hd i }
  obtain ⟨q', hq', h⟩ := IH T q
  refine ⟨q', hq', fun i => ?_⟩
  obtain ⟨s, hs⟩ := h i
  refine ⟨s, val_of_dense_val fun v hv => ?_⟩
  obtain ⟨hav, h1, h2⟩ := le_join_iff.1 hv
  obtain ⟨q'', hq'', s', hs'⟩ := hd i (v.low a hav)
  have hss : s' = s := hs q'' (hq''.trans h1) s' hs'
  refine ⟨join ha q'' (v.up a ha) up_gt, join_low_up_le v hav hq'' le_rfl, ?_⟩
  rw [← hss]
  exact hs'.mono (join_mono le_rfl h2)

/-- **No new sequences.** For at most `#I` many names of elements of a set of size `≤ 2 ^ #I` there are densely many conditions
that decide all of them. -/
theorem dense_decide [WellFoundedLT L] {S : Type u} (hS : #S ≤ 2 ^ #I) (α : WithTop L) :
    ∀ (τ : I → PName (C.Cnd α) S) (p : C.Cnd α), ∃ p' ≤ p, ∀ i, ∃ s, (τ i).Val p' s := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro τ p
    by_cases hm : ∃ i : I, (i : WithTop I) < C.O α
    · obtain ⟨j, hj⟩ := id hm
      have hIα : #I < cardBelow α := (cantor _).trans (C.large hj)
      -- we may assume that `p` has a point
      obtain ⟨p₁, hp₁, a, ha, hmax⟩ : ∃ p₁ ≤ p, ∃ a ∈ p₁.s, ∀ b ∈ p₁.s, b ≤ a := by
        by_cases hs : p.s.Nonempty
        · exact ⟨p, le_rfl, _, p.s.max'_mem hs, fun b hb => p.s.le_max' b hb⟩
        · obtain ⟨γ, hγ, -, -, hγb⟩ := p.adm.big.exists_point' hj
          refine ⟨p.add γ hγ hγb, Cnd.add_le, γ, Cnd.mem_add, fun b hb => ?_⟩
          change b ∈ insert γ p.s at hb
          rw [Finset.not_nonempty_iff_eq_empty.1 hs] at hb
          exact (Finset.mem_singleton.1 (by simpa using hb)).le
      have hlt := Cnd.lt_of_mem ha
      choose B hB hBd using fun i => exists_pure hm (hS.trans_lt (C.large hj)) (τ i)
      have hB' : C.Big α ((⋂ i, B i) ∩ p₁.A) := (big_iInter (fun _ => hIα) hB).inter p₁.adm.big
      obtain ⟨q', hq', h⟩ := decide_low (ha := hlt) (u := C.top a hlt _ hB') (hu := top_gt) τ
        (fun i q => by
          obtain ⟨q', hq', s, hs⟩ := hBd i a hlt q
          exact ⟨q', hq', s, hs.mono (stem_mono le_rfl fun γ hγ _ => mem_iInter.1 hγ.1 i)⟩)
        (IH a hlt) (p₁.low a ha)
      refine ⟨_, (join_low_up_le p₁ ha hq' ?_).trans hp₁, h⟩
      refine ⟨?_, fun γ hγ => ⟨hγ.1.2, hγ.2.1⟩⟩
      intro b hb
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
      exact absurd h2 (not_lt.2 (hmax b h1))
    · -- `α` carries no measure: there are no points above the points of `p`
      have hno : ∀ r : C.Cnd α, ∀ γ ∈ r.A, ∃ b ∈ r.s, γ ≤ b := by
        intro r γ hγ
        by_contra hcon
        push Not at hcon
        exact hm ⟨_, r.adm.o_lt hγ hcon⟩
      by_cases hs : p.s.Nonempty
      · have ha := p.s.max'_mem hs
        have hmax : ∀ b ∈ p.s, b ≤ p.s.max' hs := fun b hb => p.s.le_max' b hb
        have hlt := Cnd.lt_of_mem ha
        have hempty : ∀ γ ∈ (p.up _ hlt).A, False := fun γ hγ => by
          obtain ⟨b, hb, hle⟩ := hno p γ hγ.1
          exact absurd hγ.2 (not_lt.2 (hle.trans (hmax b hb)))
        obtain ⟨q', hq', h⟩ := decide_low (ha := hlt) (u := p.up _ hlt) (hu := up_gt) τ
          (fun i q => by
            obtain ⟨r, hr, s, hs'⟩ := (τ i).exists_val (join hlt q (p.up _ hlt) up_gt)
            obtain ⟨har, h1, h2⟩ := le_join_iff.1 hr
            refine ⟨r.low _ har, h1, s, hs'.mono (join_low_up_le r har le_rfl ⟨fun b hb => ?_, fun γ hγ => ?_⟩)⟩
            · exact (hempty b (h2.2 ((r.up _ hlt).adm.sub hb))).elim
            · exact (hempty γ hγ).elim)
          (IH _ hlt) (p.low _ ha)
        exact ⟨_, join_low_up_le p ha hq' le_rfl, h⟩
      · refine ⟨p, le_rfl, fun i => ?_⟩
        obtain ⟨q, hq, s, hs'⟩ := (τ i).exists_val p
        have hpA : p.A = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro γ hγ
          obtain ⟨b, hb, -⟩ := hno p γ hγ
          exact hs ⟨b, hb⟩
        have hpq : p ≤ q := by
          have hqA : ∀ γ ∈ q.A, False := fun γ hγ => by
            have := hq.2 hγ
            rw [hpA] at this
            exact this
          exact ⟨fun b hb => (hqA b (q.adm.sub hb)).elim, fun γ hγ => by rw [hpA] at hγ; exact hγ.elim⟩
        exact ⟨s, hs'.mono hpq⟩

end CoherentSeq
end Erdos1167
