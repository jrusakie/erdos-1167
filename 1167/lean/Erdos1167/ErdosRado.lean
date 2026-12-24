import Erdos1167.Basic

/-!
# The Erdős–Rado theorem

`expn ν n ⁺ → (ν⁺)^(n+1)_ν` for infinite `ν`, by induction on `n`.

Induction step, with `σ = expn ν n` and a well-ordered type `T` of order type `(succ σ).ord`. For `x : W`
the *canonical sequence* `canon f x : T → W` is defined by recursion: `canon f x ξ` is a point
that is different from the earlier ones and has the same type over them as `x` (it gives the same
colours `f (insert · s)` for all finite sets `s` of earlier points). The choice of the point
depends only on the earlier points and on the type, not on `x`.

* If `x` does not occur in its canonical sequence, the sequence never gets stuck, and it is
  end-homogeneous: `f (insert (canon f x ξ) s) = f (insert x s)` for all finite sets `s` of points before `ξ`.
* If every `x` occurs in its canonical sequence, say at `ξ`, then `x` is determined by `ξ` and by the
  colours `f (insert x s)`, `s` a finite set of points before `ξ`. There are only `2 ^ σ` such data.

The order of `W` is not used.
-/

open Cardinal Set

universe u

namespace Erdos1167

namespace ErdosRado

/-- The number of types over a set of size at most `σ`. -/
theorem mk_types_le {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) {ι C : Type u} (hι : #ι ≤ σ) (hC : #C ≤ σ) :
    #(Finset ι → C) ≤ 2 ^ σ := by
  have hfin : #(Finset ι) ≤ σ := by
    rcases finite_or_infinite ι with h | h
    · exact (Cardinal.lt_aleph0_of_finite _).le.trans hσ
    · rwa [Cardinal.mk_finset_of_infinite]
  calc #(Finset ι → C) = #C ^ #(Finset ι) := (Cardinal.power_def _ _).symm
    _ ≤ σ ^ #(Finset ι) := Cardinal.power_le_power_right hC
    _ ≤ σ ^ σ := Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hσ).ne' hfin
    _ = 2 ^ σ := Cardinal.power_self_eq hσ

section Canonical

variable {W C T : Type u} [DecidableEq W] [Nonempty W] [LinearOrder T] [WellFoundedLT T]

/-- A point outside the range of `prev` whose type over `prev` is `p`, if there is one. -/
noncomputable def next {ι : Type u} (f : Finset W → C) (prev : ι → W) (p : Finset ι → C) : W :=
  Classical.epsilon fun z =>
    (∀ i, prev i ≠ z) ∧ ∀ s : Finset ι, f (insert z (s.image prev)) = p s

/-- The canonical sequence of `x`. -/
noncomputable def canon (f : Finset W → C) (x : W) : T → W :=
  WellFoundedLT.fix fun ξ ih => next f (fun η : Iio ξ => ih η.1 η.2)
    fun s => f (insert x (s.image fun η : Iio ξ => ih η.1 η.2))

theorem canon_eq (f : Finset W → C) (x : W) (ξ : T) :
    canon f x ξ = next f (fun η : Iio ξ => canon f x η.1)
      fun s => f (insert x (s.image fun η : Iio ξ => canon f x η.1)) :=
  WellFoundedLT.fix_eq _ ξ

/-- As long as `x` has not occurred, its canonical sequence is end-homogeneous. -/
theorem canon_spec (f : Finset W → C) {x : W} (ξ : T) (hx : ∀ η < ξ, canon f x η ≠ x) :
    (∀ η < ξ, canon f x η ≠ canon f x ξ) ∧
      ∀ s : Finset T, (∀ η ∈ s, η < ξ) →
        f (insert (canon f x ξ) (s.image (canon f x))) = f (insert x (s.image (canon f x))) := by
  have key := Classical.epsilon_spec (p := fun z : W =>
    (∀ i : Iio ξ, canon f x i.1 ≠ z) ∧ ∀ s : Finset (Iio ξ),
      f (insert z (s.image fun η : Iio ξ => canon f x η.1)) =
        f (insert x (s.image fun η : Iio ξ => canon f x η.1)))
    ⟨x, fun i => hx i.1 i.2, fun s => rfl⟩
  have e := canon_eq f x ξ
  unfold next at e
  rw [← e] at key
  refine ⟨fun η hη => key.1 ⟨η, hη⟩, fun s hs => ?_⟩
  have hs' : (s.subtype (· ∈ Iio ξ)).image (fun η : Iio ξ => canon f x η.1) =
      s.image (canon f x) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨⟨η, hη⟩, hmem, rfl⟩
      exact ⟨η, hmem, rfl⟩
    · rintro ⟨η, hmem, rfl⟩
      exact ⟨⟨η, hs η hmem⟩, hmem, rfl⟩
  rw [← hs']
  exact key.2 _

/-- The canonical sequence up to `ξ` is determined by the type of `x` over the points before `ξ`. -/
theorem canon_congr (f : Finset W → C) {x y : W} (ξ : T)
    (h : ∀ s : Finset (Iio ξ), f (insert x (s.image fun η => canon f x η.1)) =
      f (insert y (s.image fun η => canon f y η.1))) (η : T) (hη : η ≤ ξ) :
    canon f x η = canon f y η := by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    have hprev : (fun ζ : Iio η => canon f x ζ.1) = fun ζ : Iio η => canon f y ζ.1 :=
      funext fun ζ => ih ζ.1 ζ.2 ((le_of_lt ζ.2).trans hη)
    have htype : (fun s : Finset (Iio η) =>
          f (insert x (s.image fun ζ : Iio η => canon f x ζ.1))) =
        fun s : Finset (Iio η) => f (insert y (s.image fun ζ : Iio η => canon f y ζ.1)) := by
      funext s
      have := h (s.image fun ζ => ⟨ζ.1, lt_of_lt_of_le ζ.2 hη⟩)
      simpa only [Finset.image_image, Function.comp_def] using this
    rw [canon_eq f x η, canon_eq f y η, htype, hprev]

/-- If every point occurs in its canonical sequence, there are at most `2 ^ σ` points. -/
theorem mk_le_of_forall_occurs {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hT : #T ≤ 2 ^ σ)
    (hTi : ∀ ξ : T, #(Iio ξ) ≤ σ) (hC : #C ≤ σ) (f : Finset W → C)
    (h : ∀ x : W, ∃ ξ : T, canon f x ξ = x) : #W ≤ 2 ^ σ := by
  choose r hr using h
  let tp : ∀ ξ : T, W → Finset (Iio ξ) → C := fun ξ x s =>
    f (insert x (s.image fun η : Iio ξ => canon f x η.1))
  let code : W → Σ ξ : T, (Finset (Iio ξ) → C) := fun x => ⟨r x, tp (r x) x⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have h1 : r x = r y := congrArg Sigma.fst hxy
    have h2 : (⟨r x, tp (r x) x⟩ : Σ ξ : T, (Finset (Iio ξ) → C)) = ⟨r y, tp (r y) y⟩ := hxy
    rw [← h1] at h2
    have h3 : tp (r x) x = tp (r x) y := sigma_mk_injective h2
    calc x = canon f x (r x) := (hr x).symm
      _ = canon f y (r x) := canon_congr f (r x) (fun s => congrFun h3 s) (r x) le_rfl
      _ = canon f y (r y) := by rw [h1]
      _ = y := hr y
  calc #W ≤ #(Σ ξ : T, (Finset (Iio ξ) → C)) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.sum fun ξ : T => #(Finset (Iio ξ) → C) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum fun _ : T => 2 ^ σ :=
      Cardinal.sum_le_sum _ _ fun ξ => mk_types_le hσ (hTi ξ) hC
    _ = #T * 2 ^ σ := Cardinal.sum_const' _ _
    _ ≤ 2 ^ σ * 2 ^ σ := by gcongr
    _ = 2 ^ σ := Cardinal.mul_eq_self (hσ.trans (Cardinal.cantor σ).le)

end Canonical

/-- The end-homogeneous set lemma. -/
theorem exists_endHomogeneous {W C T : Type u} [DecidableEq W] [LinearOrder T] [WellFoundedLT T]
    {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hT : #T ≤ 2 ^ σ) (hTi : ∀ ξ : T, #(Iio ξ) ≤ σ)
    (hC : #C ≤ σ) (hW : Order.succ (2 ^ σ) ≤ #W) (f : Finset W → C) :
    ∃ (x : W) (e : T → W), Function.Injective e ∧
      ∀ ξ, ∀ s : Finset T, (∀ η ∈ s, η < ξ) →
        f (insert (e ξ) (s.image e)) = f (insert x (s.image e)) := by
  have hlt : 2 ^ σ < #W := (Order.lt_succ _).trans_le hW
  have : Nonempty W := Cardinal.mk_ne_zero_iff.1 (ne_bot_of_gt hlt)
  obtain ⟨x, hx⟩ : ∃ x : W, ∀ ξ : T, canon f x ξ ≠ x := by
    by_contra! hcon
    exact hlt.not_ge (mk_le_of_forall_occurs hσ hT hTi hC f hcon)
  refine ⟨x, canon f x, fun a b hab => ?_, fun ξ => (canon_spec f ξ fun η _ => hx η).2⟩
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab ((canon_spec f b fun η _ => hx η).1 a h)
  · exact h
  · exact absurd hab.symm ((canon_spec f a fun η _ => hx η).1 b h)

/-- A homogeneous set for the colouring `s ↦ f (insert x (e '' s))` of the `(n+1)`-element sets
gives a homogeneous set for the colouring `f` of the `(n+2)`-element sets. -/
theorem homogeneous_image {W C T : Type u} [DecidableEq W] [LinearOrder T] {f : Finset W → C}
    {x : W} {e : T → W} (he : Function.Injective e)
    (hhom : ∀ ξ, ∀ s : Finset T, (∀ η ∈ s, η < ξ) →
      f (insert (e ξ) (s.image e)) = f (insert x (s.image e)))
    {n : ℕ} {H : Set T} {c : C}
    (hc : ∀ s : Finset T, ↑s ⊆ H → s.card = n + 1 → f (insert x (s.image e)) = c)
    (s : Finset W) (hs : ↑s ⊆ e '' H) (hcard : s.card = n + 2) : f s = c := by
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
  rw [Finset.card_image_of_injective _ he] at hcard
  have hne : t.Nonempty := Finset.card_pos.1 (by omega)
  have hmem := t.max'_mem hne
  have h1 : t.image e = insert (e (t.max' hne)) ((t.erase (t.max' hne)).image e) := by
    rw [← Finset.image_insert, Finset.insert_erase hmem]
  rw [h1, hhom _ _ fun η hη => Finset.lt_max'_of_mem_erase_max' _ _ hη]
  refine hc _ (fun η hη => ht (Finset.mem_of_mem_erase hη)) ?_
  rw [Finset.card_erase_of_mem hmem, hcard]
  rfl

/-- The iterated exponentials are at least `ν`. -/
theorem le_expn (ν : Cardinal.{u}) (n : ℕ) : ν ≤ expn ν n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (Cardinal.cantor _).le

/-- The case `n = 0`: the pigeonhole principle. -/
theorem base {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) {W C : Type u} (hW : Order.succ ν ≤ #W)
    (hC : #C ≤ ν) (f : Finset W → C) :
    ∃ H : Set W, #H = Order.succ ν ∧
      ∃ c, ∀ s : Finset W, ↑s ⊆ H → s.card = 1 → f s = c := by
  obtain ⟨c, hc⟩ := Cardinal.infinite_pigeonhole_card (fun w : W => f {w}) (Order.succ ν) hW
    (hν.trans (Order.le_succ ν))
    (by rw [(Cardinal.isRegular_succ hν).cof_ord]; exact hC.trans_lt (Order.lt_succ ν))
  obtain ⟨H, hH, hcard⟩ := Cardinal.le_mk_iff_exists_subset.1 hc
  refine ⟨H, hcard, c, fun s hs h1 => ?_⟩
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h1
  exact hH (hs (by simp))

/-- The Erdős–Rado theorem, without an order on `W`. -/
theorem main (n : ℕ) {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) {C : Type u} (hC : #C ≤ ν) :
    ∀ {W : Type u}, Order.succ (expn ν n) ≤ #W → ∀ f : Finset W → C,
      ∃ H : Set W, #H = Order.succ ν ∧
        ∃ c, ∀ s : Finset W, ↑s ⊆ H → s.card = n + 1 → f s = c := by
  induction n with
  | zero => exact fun hW f => base hν hW hC f
  | succ n ih =>
    intro W hW f
    classical
    have hT : #(Order.succ (expn ν n)).ord.ToType = Order.succ (expn ν n) :=
      Cardinal.mk_ord_toType _
    obtain ⟨x, e, he, hhom⟩ := exists_endHomogeneous (T := (Order.succ (expn ν n)).ord.ToType)
      (hν.trans (le_expn ν n)) (hT.trans_le (Order.succ_le_of_lt (Cardinal.cantor _)))
      (fun ξ => Order.lt_succ_iff.1 (by simpa using Cardinal.mk_Iio_lt ξ))
      (hC.trans (le_expn ν n)) hW f
    obtain ⟨H, hH, c, hc⟩ := ih hT.ge fun s => f (insert x (s.image e))
    exact ⟨e '' H, (Cardinal.mk_image_eq he).trans hH, c, homogeneous_image he hhom hc⟩

end ErdosRado

/-- The Erdős–Rado theorem. -/
theorem erdos_rado (n : ℕ) {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) {W : Type u} [LinearOrder W]
    [WellFoundedLT W] (hW : Order.succ (expn ν n) ≤ #W) {C : Type u} (hC : #C ≤ ν)
    (f : Finset W → C) :
    ∃ H : Set W, #H = Order.succ ν ∧
      ∃ c, ∀ s : Finset W, ↑s ⊆ H → s.card = n + 1 → f s = c :=
  ErdosRado.main n hν hC hW f

end Erdos1167
