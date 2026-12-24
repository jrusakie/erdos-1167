import Transfer.Magidor

/-!
# The first extension: what the Cohen forcing forces

`PhiV K L B D` is a closed formula. It says that `lam = #L` is regular, uncountable and a strong limit, that there are at least `|K|` subsets of `lam`, and that there is a
function `g : B → 2` such that the systems `D` of ground-model data, evaluated with `g`, satisfy the clauses of `CohenClass`. The last clause (`stepF`) begins with a
quantifier over all functions `F` of the extension.

* `cohenClass_of_holds` and the lemmas before it are applied in `V = V₀[g]`: if `PhiV K L B D` is true, then the hypotheses of `main_V` about `K` and `L` hold, except that `lam` is supercompact up to
  a cardinal `ρ ≥ 2 ^ 2 ^ lam`.
* `forced_PhiV` is applied in `V₀`: every Cohen condition forces `PhiV K L B D`, for explicit `K`, `B` and `D`.
-/

open Cardinal Set
universe u
namespace Erdos1167
open Fm PName

/-- Data in the ground model: for every `n` a set `Fr n` of indices; an index `σ` has a subset `X n σ` of `K` and an assignment `pt n σ` of elements of `B`. -/
structure Systems (K L B : Type u) where
  Fr : ℕ → Type u
  X : ∀ n, Fr n → Set K
  pt : ∀ n, Fr n → Finset K → L → B

section formulas
variable (V : Type u → Type u → Type u)

/-- Every function from an initial segment of `L` to `L` is bounded. -/
def boundF (L : Type u) [LT L] : Fm V :=
  all fun b : L => allF fun g : V {x // x < b} L => ex fun d : L => all fun j : {x // x < b} => all fun y : L => imp (eq g j y) (chk (y < d))

/-- Some initial segment of `L` is infinite. -/
def uncF (L : Type u) [LT L] : Fm V := ex fun b : L => all fun s : Finset L => ex fun x : L => chk (x < b ∧ x ∉ s)

/-- For every `b` there is an enumeration, on an initial segment of `L`, of all subsets of `{x // x < b}`. -/
def powF (L : Type u) [LT L] : Fm V :=
  all fun b : L => ex fun d : L => exF fun E : V ({x // x < d} × {x // x < b}) Bit => allF fun H : V {x // x < b} Bit =>
    ex fun j : {x // x < d} => all fun x : {x // x < b} => all fun s : Bit.{u} => imp (eq H x s) (eq E (j, x) s)

/-- Every subset of `X ∩ {u | u < y}` that is the range of a function on an initial segment of `L` is bounded below `y` in `X`. -/
def limF {K : Type u} (L : Type u) [LT K] [LT L] (X : Set K) (y : K) : Fm V :=
  all fun b : L => allF fun z : V {x // x < b} K => imp
    (all fun j : {x // x < b} => all fun u : K => imp (eq z j u) (chk (u ∈ X ∧ u < y)))
    (ex fun w : K => and (chk (w ∈ X ∧ w < y)) (all fun j : {x // x < b} => all fun u : K => imp (eq z j u) (chk (u < w))))

variable {V}

/-- `f x = f' x'`. -/
def sameF {X X' S : Type u} (f : V X S) (x : X) (f' : V X' S) (x' : X') : Fm V := ex fun s : S => and (eq f x s) (eq f' x' s)

variable {K L B : Type u} [LinearOrder K] [LinearOrder L]

/-- The clause `IsGen` for the system with the set `X` and the bits `g (pt v x)`. -/
def genF (g : V B Bit) (X : Set K) (pt : Finset K → L → B) : Fm V :=
  all fun y : K => imp (chk (y ∈ X)) (imp (limF V L X y)
    (all fun b : L => allF fun z : V {x // x < b} K => imp (all fun j : {x // x < b} => all fun u : K => imp (eq z j u) (chk (u ∈ X ∧ u ≠ y)))
      (all fun d : L => allF fun r : V (Finset K × L) Bit => ex fun w : K => and (chk (w ∈ X ∧ w < y)) (and
        (all fun j : {x // x < b} => all fun u : K => imp (eq z j u) (chk (u ≠ w ∧ (u < w ↔ u < y))))
        (all fun v : Finset K => imp (chk (v.card ≤ 2)) (imp (all fun u : K => imp (chk (u ∈ v ∧ u ≠ y)) (ex fun j : {x // x < b} => eq z j u))
          (all fun x : L => imp (chk (x < d)) (sameF g (pt (insert w v) x) r (v, x)))))))))

/-- The clause `Extends`: the bits of the first system can be read off from the second one. -/
def extF (X' : Set K) (pt pt' : Finset K → L → B) : Fm V :=
  exF fun i : V (ULift.{u} ℕ × L) L => and
    (all fun m : ULift.{u} ℕ => all fun x : L => all fun x' : L => all fun z : L => imp (eq i (m, x) z) (imp (eq i (m, x') z) (chk (x = x'))))
    (all fun v : Finset K => imp (chk (↑v ⊆ X' ∧ v.card ≤ 3)) (all fun x : L => all fun z : L => imp (eq i (⟨v.card⟩, x) z) (chk (pt v x = pt' v z))))

/-- The clause `Captures` for the function `F`. -/
def capF (g : V B Bit) (X' : Set K) (pt' : Finset K → L → B) (F : V (Finset K × L) L) : Fm V :=
  all fun y : K => all fun t : Finset K => imp (chk (y ∈ X' ∧ ↑t ⊆ X' ∧ y ∉ t ∧ t.card ≤ 2)) (all fun a : L => ex fun d : L => all fun w : K =>
    imp (chk (w ∈ X' ∧ SamePos (t : Set K) w y)) (imp
      (all fun v : Finset K => imp (chk (v ⊆ t)) (all fun x : L => imp (chk (x < d)) (sameF g (pt' (insert w v) x) g (pt' (insert y v) x))))
      (sameF F (insert w t, a) F (insert y t, a))))

/-- The clause `step`: it is about all functions `F`. -/
def stepF (D : Systems K L B) (g : V B Bit) (n : ℕ) (σ : D.Fr (n + 1)) : Fm V :=
  allF fun F : V (Finset K × L) L => ex fun σ' : D.Fr n => and
    (all fun x : K => imp (chk (x ∈ D.X n σ')) (and (chk (x ∈ D.X (n + 1) σ)) (limF V L (D.X (n + 1) σ) x)))
    (and (extF (D.X n σ') (D.pt (n + 1) σ) (D.pt n σ')) (capF g (D.X n σ') (D.pt n σ') F))

variable (V) in
/-- The formula for the model `V`. -/
def phiV (K L B : Type u) [LinearOrder K] [LinearOrder L] (D : Systems K L B) : Fm V :=
  and (wfF V K) (and (wfF V L) (and (boundF V L) (and (uncF V L) (and (powF V L) (and (rowsF V K L)
    (exF fun g : V B Bit => and (ex fun _ : D.Fr 3 => chk True)
      (and (all fun n : ULift.{u} ℕ => all fun σ : D.Fr n.down => and (genF g (D.X _ σ) (D.pt _ σ)) (ex fun y : K => and (chk (y ∈ D.X _ σ)) (limF V L (D.X _ σ) y)))
        (all fun n : ULift.{u} ℕ => all fun σ : D.Fr (n.down + 1) => stepF D g n.down σ))))))))

end formulas

/-- The closed formula for the model `V`. -/
def PhiV (K L B : Type u) [LinearOrder K] [LinearOrder L] (D : Systems K L B) : Closed.{u} where
  fm V := phiV V K L B D
  uniform R := by unfold phiV wfF boundF uncF powF rowsF genF stepF extF capF sameF limF; uniform_tac

/-! ### Applied in `V` -/

section holds
variable {K L B : Type u} [LinearOrder K] [LinearOrder L]

theorem bound_of_holds (h : (boundF Fn L).holds) (b : L) (g : Iio b → L) : ∃ d, ∀ j, g j < d := by
  have h : ∀ b : L, ∀ g : {x // x < b} → L, ∃ d, ∀ j y, g j = y → y < d := h
  obtain ⟨d, hd⟩ := h b g
  exact ⟨d, fun j => hd j _ rfl⟩

theorem mk_Iio_lt_of_bound (h : (boundF Fn L).holds) (b : L) : #(Iio b) < #L := by
  refine not_le.1 fun hle => ?_
  obtain ⟨e⟩ := hle
  have : Nonempty L := ⟨b⟩
  obtain ⟨d, hd⟩ := bound_of_holds h b (Function.invFun e)
  have h1 := hd (e d)
  rw [Function.leftInverse_invFun e.injective d] at h1
  exact lt_irrefl _ h1

theorem aleph0_lt_of_holds (hb : (boundF Fn L).holds) (h : (uncF Fn L).holds) : ℵ₀ < #L := by
  obtain ⟨b, h⟩ := h
  have h : ∀ s : Finset L, ∃ x, x < b ∧ x ∉ s := h
  refine lt_of_le_of_lt ?_ (mk_Iio_lt_of_bound hb b)
  have : Infinite (Iio b) := by
    refine Set.infinite_coe_iff.2 fun hf => ?_
    obtain ⟨x, hx, hx'⟩ := h hf.toFinset
    exact hx' (hf.mem_toFinset.2 hx)
  exact aleph0_le_mk _

theorem regular_of_holds [WellFoundedLT L] (h : (boundF Fn L).holds) (hω : ℵ₀ ≤ #L) : (#L).IsRegular := by
  refine ⟨hω, not_lt.1 fun hlt => ?_⟩
  have h1 : Ordinal.type (α := L) (· < ·) = (#L).ord := by
    refine le_antisymm (not_lt.1 fun h' => ?_) (ord_le_type _)
    obtain ⟨b, hb⟩ := Ordinal.typein_surj (α := L) (· < ·) h'
    have h2 := congrArg Ordinal.card hb
    rw [Ordinal.card_typein, card_ord] at h2
    exact (mk_Iio_lt_of_bound h b).ne h2
  rw [← h1, Ordinal.cof_type] at hlt
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq (α := L)
  obtain ⟨b, hb⟩ := CoherentSeq.exists_Iio_eq (L := L) (hsc ▸ hlt)
  obtain ⟨e⟩ := Cardinal.eq.1 hb
  obtain ⟨d, hd⟩ := bound_of_holds h b fun j => (e j).1
  obtain ⟨x, hx, hdx⟩ := hs d
  have h2 := hd (e.symm ⟨x, hx⟩)
  rw [Equiv.apply_symm_apply] at h2
  exact absurd h2 (not_lt.2 hdx)

theorem strongLimit_of_holds [WellFoundedLT L] (hb : (boundF Fn L).holds) (h : (powF Fn L).holds) : ∀ c < #L, 2 ^ c < #L := by
  classical
  intro c hc
  obtain ⟨b, rfl⟩ := CoherentSeq.exists_Iio_eq (L := L) hc
  obtain ⟨d, E, h⟩ := h b
  have h : ∀ H : {x // x < b} → Bit.{u}, ∃ j : {x // x < d}, ∀ x, ∀ s, H x = s → E (j, x) = s := h
  refine lt_of_le_of_lt ?_ (mk_Iio_lt_of_bound hb d)
  rw [← mk_set]
  refine mk_le_of_surjective (f := fun j : Iio d => {x : Iio b | E (j, x) = tt}) fun A => ?_
  obtain ⟨j, hj⟩ := h fun x => ⟨decide (x ∈ A)⟩
  refine ⟨j, Set.ext fun x => ?_⟩
  change E (j, x) = tt ↔ x ∈ A
  rw [hj x _ rfl]
  simp only [ULift.up_inj, decide_eq_true_eq]
  exact Iff.rfl

theorem limPts_iff [WellFoundedLT L] (hLi : ∀ a : L, #(Iio a) < #L) {X : Set K} {y : K} : y ∈ limPts #L X ↔ y ∈ X ∧ (limF Fn L X y).holds := by
  have e : (limF Fn L X y).holds ↔ ∀ b : L, ∀ z : {x // x < b} → K, (∀ j u, z j = u → u ∈ X ∧ u < y) → ∃ w, (w ∈ X ∧ w < y) ∧ ∀ j u, z j = u → u < w := Iff.rfl
  rw [e]
  refine and_congr_right fun _ => ⟨fun h b z hz => ?_, fun h Z hZ hZc => ?_⟩
  · obtain ⟨w, hw, h1, h2⟩ := h (range z) (by rintro _ ⟨j, rfl⟩; exact hz j _ rfl) (mk_range_le.trans_lt (hLi b))
    exact ⟨w, ⟨hw, h1⟩, fun j u hu => h2 u ⟨j, hu⟩⟩
  · obtain ⟨b, hb⟩ := CoherentSeq.exists_Iio_eq (L := L) hZc
    obtain ⟨f⟩ := Cardinal.eq.1 hb
    obtain ⟨w, ⟨hw, h1⟩, h2⟩ := h b (fun j => (f j).1) (by rintro j _ rfl; exact hZ (f j).2)
    exact ⟨w, hw, h1, fun z hz => h2 (f.symm ⟨z, hz⟩) z (by simp)⟩

theorem isGen_of_holds [WellFoundedLT L] (hLi : ∀ a : L, #(Iio a) < #L) {g : B → Bit.{u}} {X : Set K} {pt : Finset K → L → B}
    (h : (genF (V := Fn) g X pt).holds) : IsGen X fun v x => g (pt v x) = tt := by
  classical
  intro y hy Z hZ hyZ hZc d r
  obtain ⟨hyX, hlim⟩ := (limPts_iff hLi).1 hy
  obtain ⟨b, hb⟩ := CoherentSeq.exists_Iio_eq (L := L) hZc
  obtain ⟨f⟩ := Cardinal.eq.1 hb
  obtain ⟨w, ⟨hw, hwy⟩, h1, h2⟩ := h y hyX hlim b (fun j => (f j).1)
    (by rintro j _ rfl; exact ⟨hZ (f j).2, fun he => hyZ (he ▸ (f j).2)⟩) d (fun z => ⟨decide (r z.1 z.2)⟩)
  have h1 : ∀ j u, (f j).1 = u → u ≠ w ∧ (u < w ↔ u < y) := h1
  have h2 : ∀ v : Finset K, v.card ≤ 2 → (∀ u, (u ∈ v ∧ u ≠ y) → ∃ j, (f j).1 = u) → ∀ x, x < d →
      ∃ s, g (pt (insert w v) x) = s ∧ (⟨decide (r v x)⟩ : Bit.{u}) = s := h2
  refine ⟨w, hw, hwy, ⟨fun hwZ => ?_, fun z hz => ?_⟩, fun v hv hvc x hx => ?_⟩
  · exact (h1 (f.symm ⟨w, hwZ⟩) w (by simp)).1 rfl
  · exact (h1 (f.symm ⟨z, hz⟩) z (by simp)).2
  · obtain ⟨s, hs, hs'⟩ := h2 v hvc (fun u hu => ⟨f.symm ⟨u, (hv hu.1).resolve_left hu.2⟩, by simp⟩) x hx
    change g (pt (insert w v) x) = tt ↔ r v x
    rw [hs, ← hs']
    simp

/-- **Applied in `V`.** The clauses of `PhiV` give the principle `CohenClass`. -/
def cohenClass_of_holds [WellFoundedLT L] (hLi : ∀ a : L, #(Iio a) < #L) {D : Systems K L B} {g : B → Bit.{u}}
    (hne : Nonempty (D.Fr 3)) (hgen : ∀ n, ∀ σ : D.Fr n, (genF (V := Fn) g (D.X _ σ) (D.pt _ σ)).holds)
    (hlim : ∀ n, ∀ σ : D.Fr n, ∃ y, y ∈ D.X _ σ ∧ (limF Fn L (D.X _ σ) y).holds) (hstep : ∀ n, ∀ σ : D.Fr (n + 1), (stepF (V := Fn) D g n σ).holds) :
    CohenClass K L where
  sys n := range fun σ : D.Fr n => (D.X n σ, fun v x => g (D.pt n σ v x) = tt)
  nonempty := range_nonempty _
  gen := by
    rintro n _ ⟨σ, rfl⟩
    exact isGen_of_holds hLi (hgen n σ)
  lim_nonempty := by
    rintro n _ ⟨σ, rfl⟩
    obtain ⟨y, hy⟩ := hlim n σ
    exact ⟨y, (limPts_iff hLi).2 hy⟩
  step := by
    rintro n _ ⟨σ, rfl⟩ F
    obtain ⟨σ', h1, ⟨i, hi, h2⟩, h3⟩ := hstep n σ fun z => F z.1 z.2
    refine ⟨_, ⟨σ', rfl⟩, fun x hx => (limPts_iff hLi).2 (h1 x hx), ⟨fun m x => i (⟨m⟩, x), fun m x x' he => hi ⟨m⟩ x x' _ he rfl, fun v hv hvc x => ?_⟩, ?_⟩
    · have h4 : D.pt (n + 1) σ v x = D.pt n σ' v (i (⟨v.card⟩, x)) := h2 v ⟨hv, hvc⟩ x _ rfl
      change g (D.pt (n + 1) σ v x) = tt ↔ _
      rw [h4]
    · intro y hy t ht hyt htc a
      obtain ⟨d, hd⟩ := h3 y t ⟨hy, ht, hyt, htc⟩ a
      refine ⟨d, fun w hw hpos hcl => ?_⟩
      obtain ⟨s, hs, hs'⟩ := hd w ⟨hw, hpos⟩ fun v (hv : v ⊆ t) x (hx : x < d) => by
        have h4 : g (D.pt n σ' (insert w v) x) = tt ↔ g (D.pt n σ' (insert y v) x) = tt := hcl v (by exact_mod_cast hv) ((Finset.card_le_card hv).trans htc) x hx
        refine ⟨g (D.pt n σ' (insert w v) x), rfl, ?_⟩
        change g (D.pt n σ' (insert y v) x) = g (D.pt n σ' (insert w v) x)
        rcases h5 : g (D.pt n σ' (insert w v) x) with ⟨b⟩
        rcases h6 : g (D.pt n σ' (insert y v) x) with ⟨b'⟩
        rw [h5, h6] at h4
        cases b <;> cases b' <;> simp_all
      exact Eq.trans hs (Eq.symm hs')

/-- **Applied in `V`.** Let `PhiV K L B D` be true, and let `lam = #L` be supercompact up to `ℶ_ω(lam)⁺`. Then there is a coherent sequence `C` such that every condition
of Magidor's forcing for `C` forces `PhiW K L`; there are at most `2 ^ lam` conditions. -/
theorem exists_forced_PhiW_full {D : Systems K L B} (h : (PhiV K L B D).Holds) (hsc : SupercompactUpTo (Order.succ (bethOmega #L)) L) :
    (#L).IsRegular ∧ ℵ₀ < #L ∧ (∀ c < #L, 2 ^ c < #L) ∧ #K ≤ 2 ^ #L ∧ Nonempty (CohenClass K L) ∧
    ∃ μ : Cardinal.{u}, 2 ^ (ℵ₀ : Cardinal.{u}) < μ ∧ μ < #L ∧ μ.ord.cof = ℵ₀ ∧ 2 ^ μ = Order.succ μ ∧
      ∃ C : CoherentSeq L (Order.succ μ).ord.ToType, Nonempty (C.Cnd ⊤) ∧ #(C.Cnd ⊤) ≤ 2 ^ #L ∧ (PhiW K L).Forced (C.Cnd ⊤) := by
  obtain ⟨hK, hL, hb, hu, hp, hr, g, ⟨σ₀, -⟩, hgl, hst⟩ := h
  have := wf_of_holds hK
  have := wf_of_holds hL
  have hω := aleph0_lt_of_holds hb hu
  have hLr := regular_of_holds hb hω.le
  have hLi := mk_Iio_lt_of_bound hb
  have hLs := strongLimit_of_holds hb hp
  have hKL := mk_le_of_holds hr
  have hcc : CohenClass K L := cohenClass_of_holds hLi (g := g) ⟨σ₀⟩ (fun n σ => (hgl ⟨n⟩ σ).1) (fun n σ => (hgl ⟨n⟩ σ).2) fun n σ => hst ⟨n⟩ σ
  obtain ⟨μ, h1, h2, h3, h4⟩ := hsc.exists_mu hLr hω hLi hLs
  have hμ : ℵ₀ < μ := (cantor _).trans h1
  have hI : #(Order.succ μ).ord.ToType = Order.succ μ := mk_ord_toType _
  have hIi : ∀ i : (Order.succ μ).ord.ToType, #(Iio i) < #(Order.succ μ).ord.ToType := fun i => mk_Iio_lt i (by rw [hI, Ordinal.type_toType])
  obtain ⟨C, hC⟩ := main_V hsc ((iterate_le_bethOmega #L 2).trans (Order.le_succ _)) hLr hω hLi hLs (by rw [hI]; exact isRegular_succ hμ.le) hIi
    (by rw [hI]; exact (Order.succ_le_of_lt (cantor μ)).trans_lt (hLs μ h2)) (Γ := Colour.{u}) (by rw [hI, mk_colour]; exact h1.trans (Order.lt_succ _)) mk_colour.ge hKL hcc
  exact ⟨hLr, hω, hLs, hKL, ⟨hcc⟩, μ, h1, h2, h3, h4, C, C.nonempty_cnd, C.mk_cnd_top_le hω.le, forced_PhiW hω hμ h3 h4 hI hIi hKL (hC none)⟩

/-- The part of `exists_forced_PhiW_full` that is used for the next model. -/
theorem exists_forced_PhiW {D : Systems K L B} (h : (PhiV K L B D).Holds) (hsc : SupercompactUpTo (Order.succ (bethOmega #L)) L) :
    ∃ (I : Type u) (_ : LinearOrder I) (C : CoherentSeq L I), Nonempty (C.Cnd ⊤) ∧ #(C.Cnd ⊤) ≤ 2 ^ #L ∧ (PhiW K L).Forced (C.Cnd ⊤) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, C, hC⟩ := exists_forced_PhiW_full h hsc
  ⟨_, inferInstance, C, hC⟩

end holds

/-! ### Applied in `V₀` -/

section forced
variable {K L B : Type u} [LinearOrder K] [LinearOrder L]

omit [LinearOrder L] in
/-- **No new short sequences.** Fewer than `lam` many names can be decided at once. -/
theorem closed_decide (hL : (#L).IsRegular) {J S : Type u} (hJ : #J < #L) (τ : J → PName (Cond B #L) S) (p : Cond B #L) :
    ∃ q ≤ p, ∃ f : J → S, ∀ j, (τ j).forces q (f j) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT J
  have : Nonempty (Cond B #L) := ⟨p⟩
  -- a lower bound of `p` and the values of `f` on a set `A`
  have hbound : ∀ (A : Set J) (f : J → Cond B #L), (∀ i ∈ A, f i ≤ p) → (∀ i ∈ A, ∀ i' ∈ A, i < i' → f i' ≤ f i) → ∃ q ≤ p, ∀ i ∈ A, q ≤ f i := by
    intro A f h1 h2
    obtain ⟨q, hq⟩ := directed_closed hL (insert p (f '' A))
      (mk_insert_le.trans_lt (add_lt_of_lt hL.aleph0_le ((mk_image_le.trans (mk_set_le _)).trans_lt hJ) (one_lt_aleph0.trans_le hL.aleph0_le))) (by
        rintro _ (rfl | ⟨i, hi, rfl⟩) _ (rfl | ⟨i', hi', rfl⟩)
        · exact ⟨_, mem_insert _ _, le_rfl, le_rfl⟩
        · exact ⟨_, mem_insert_of_mem _ ⟨i', hi', rfl⟩, h1 i' hi', le_rfl⟩
        · exact ⟨_, mem_insert_of_mem _ ⟨i, hi, rfl⟩, le_rfl, h1 i hi⟩
        · rcases lt_trichotomy i i' with h | rfl | h
          · exact ⟨_, mem_insert_of_mem _ ⟨i', hi', rfl⟩, h2 i hi i' hi' h, le_rfl⟩
          · exact ⟨_, mem_insert_of_mem _ ⟨i, hi, rfl⟩, le_rfl, le_rfl⟩
          · exact ⟨_, mem_insert_of_mem _ ⟨i, hi, rfl⟩, le_rfl, h2 i' hi' i hi h⟩)
    exact ⟨q, hq p (mem_insert _ _), fun i hi => hq _ (mem_insert_of_mem _ ⟨i, hi, rfl⟩)⟩
  obtain ⟨f, hf⟩ := SCAux.exists_rec (J := J) (β := Cond B #L) (fun j f b => b ≤ p ∧ (∀ i < j, b ≤ f i) ∧ ∃ s, (τ j).forces b s)
    (fun j f f' b h ⟨h1, h2, h3⟩ => ⟨h1, fun i hi => h i hi ▸ h2 i hi, h3⟩) (fun j f h => by
      obtain ⟨q, hq, hq'⟩ := hbound (Iio j) f (fun i hi => (h i hi).1) fun i _ i' hi' hii => (h i' hi').2.1 i hii
      obtain ⟨r, hr, s, hs⟩ := (τ j).dense q
      exact ⟨r, hr.trans hq, fun i hi => hr.trans (hq' i hi), s, hs⟩)
  obtain ⟨q, hq, hq'⟩ := hbound univ f (fun i _ => (hf i).1) fun i _ i' _ hii => (hf i').2.1 i hii
  choose s hs using fun j => (hf j).2.2
  exact ⟨q, hq, s, fun j => (τ j).mono (hq' j (mem_univ j)) (hs j)⟩

omit [LinearOrder L] in
/-- Fewer than `lam` many bits can be decided at once. -/
theorem exists_dom (hL : ℵ₀ ≤ #L) (S : Set B) (hS : #S < #L) (p : Cond B #L) : ∃ q ≤ p, S ⊆ q.dom :=
  ⟨⟨p.dom ∪ S, (mk_union_le _ _).trans_lt (add_lt_of_lt hL p.small hS), p.val⟩, ⟨subset_union_left, fun _ _ => Iff.rfl⟩, subset_union_right⟩

/-- The name of the generic function `g : B → 2`. -/
def bitName (hL : ℵ₀ ≤ #L) (b : B) : PName (Cond B #L) Bit.{u} where
  forces p s := p.Dec b (s.down = true)
  mono h hs := ⟨h.1 hs.1, (h.2 b hs.1).trans hs.2⟩
  func := by
    rintro p ⟨s⟩ ⟨s'⟩ h h'
    have h1 : s = true ↔ s' = true := h.2.symm.trans h'.2
    cases s <;> cases s' <;> simp_all
  dense p := by
    classical
    obtain ⟨q, hq, hb⟩ := exists_dom hL {b} ((lt_aleph0_of_finite _).trans_le hL) p
    exact ⟨q, hq, ⟨decide (q.val b)⟩, hb rfl, by simp⟩

omit [LinearOrder L] in
theorem bitName_forces (hL : ℵ₀ ≤ #L) {b : B} {p : Cond B #L} {s : Bit.{u}} (h : p.Dec b (s.down = true)) : (bitName hL b).forces p s := h

theorem frc_boundF (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (p : Cond B #L) : Frc p (boundF _ L) := by
  intro b g q _
  obtain ⟨r, hr, f, hf⟩ := closed_decide hL (hLi b) g q
  obtain ⟨d, hd⟩ := Frames.exists_bound hL hLi (hLi b) f
  exact ⟨r, hr, d, fun j y r' hr' hv => (hv r' le_rfl _ ((g j).mono hr' (hf j))) ▸ hd j⟩

theorem frc_uncF [WellFoundedLT L] (hω : ℵ₀ < #L) (p : Cond B #L) : Frc p (uncF _ L) := by
  obtain ⟨b, hb⟩ := CoherentSeq.exists_Iio_ge (L := L) hω
  have : Infinite (Iio b) := infinite_iff.2 hb
  refine forced_ex_of b fun s q _ => ?_
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (s.subtype (· ∈ Iio b))
  exact ⟨q, le_rfl, x.1, x.2, fun h => hx (Finset.mem_subtype.2 h)⟩

theorem bit_decide (b : Bit.{u}) [Decidable (b = tt)] : (⟨decide (b = tt)⟩ : Bit.{u}) = b := by
  rcases b with ⟨b⟩
  cases b <;> simp

theorem frc_powF [WellFoundedLT L] (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) (p : Cond B #L) : Frc p (powF _ L) := by
  classical
  intro b
  obtain ⟨d, hd⟩ := CoherentSeq.exists_Iio_eq (L := L) (hLs _ (hLi b))
  rw [← mk_set] at hd
  obtain ⟨e⟩ := Cardinal.eq.1 hd
  refine forced_ex_of d (forced_exF_of (fun z => check _ (⟨decide (z.2 ∈ e z.1)⟩ : Bit.{u})) fun H q _ => ?_)
  obtain ⟨r, hr, f, hf⟩ := closed_decide hL (hLi b) H q
  refine ⟨r, hr, e.symm {x | f x = tt}, fun x s r' hr' hv => check_val.2 ?_⟩
  have h1 : f x = s := hv r' le_rfl _ ((H x).mono hr' (hf x))
  rw [← h1]
  have h3 : x ∈ e (e.symm {x | f x = tt}) ↔ f x = tt := by rw [Equiv.apply_symm_apply]; exact Iff.rfl
  change (⟨decide (x ∈ e (e.symm {x | f x = tt}))⟩ : Bit.{u}) = f x
  rw [decide_eq_decide.2 h3]
  exact bit_decide _

omit [LinearOrder K] [LinearOrder L] in
theorem frc_rowsF_bit (hL : ℵ₀ ≤ #L) (row : K × L ↪ B) (p : Cond B #L) : Frc p (rowsF _ K L) := by
  classical
  refine forced_exF_of (fun z => bitName hL (row z)) fun y y' q _ (hne : y ≠ y') r hr => ?_
  obtain ⟨r', hr', x, s, h1, h2⟩ := ground_rows hL row hne r
  refine ⟨r', hr', x, forced_ex_of (⟨decide s⟩ : Bit.{u}) ⟨val_of_forces (bitName_forces hL (by simpa using h1)), fun r₁ hr₁ hv => ?_⟩⟩
  have h3 := hv r₁ le_rfl (⟨decide (¬ s)⟩ : Bit.{u}) ((bitName hL _).mono hr₁ (bitName_forces hL (by simpa using h2)))
  simp only [ULift.up_inj, decide_eq_decide] at h3
  exact not_iff_self h3

/-! #### Points of high cofinality -/

variable {W : Type u} [LinearOrder W]

theorem frc_limF (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (f : W ↪o K) {η : W} (hη : HighCof L η) (p : Cond B #L) :
    Frc p (limF _ L (range f) (f η)) := by
  intro b z q _ hz r hr
  obtain ⟨r', hr', z₀, hz₀⟩ := closed_decide hL (hLi b) z r
  have h1 : ∀ j, z₀ j ∈ range f ∧ z₀ j < f η := fun j => hz j (z₀ j) r' (hr'.trans hr) (val_of_forces (hz₀ j))
  obtain ⟨w, hw, h2⟩ := hη (f ⁻¹' range z₀) (by rintro x ⟨j, hj⟩; exact f.lt_iff_lt.1 (hj ▸ (h1 j).2))
    ((mk_preimage_of_injective _ _ f.injective).trans_lt (mk_range_le.trans_lt (hLi b)))
  refine ⟨r', hr', f w, ⟨⟨w, rfl⟩, f.lt_iff_lt.2 hw⟩, fun j u r₁ hr₁ hv => ?_⟩
  obtain rfl : z₀ j = u := hv r₁ le_rfl _ ((z j).mono hr₁ (hz₀ j))
  obtain ⟨x, hx⟩ := (h1 j).1
  change z₀ j < f w
  rw [← hx]
  exact f.lt_iff_lt.2 (h2 x ⟨j, hx.symm⟩)

theorem highCof_of_frc [WellFoundedLT L] (f : W ↪o K) {η : W} {p : Cond B #L} (h : Frc p (limF _ L (range f) (f η))) : HighCof L η := by
  intro Z hZ hZc
  obtain ⟨b, hb⟩ := CoherentSeq.exists_Iio_eq (L := L) hZc
  obtain ⟨e⟩ := Cardinal.eq.1 hb
  obtain ⟨r, -, w, ⟨⟨w', hw'⟩, hw⟩, h1⟩ := h b (fun j => check _ (f (e j).1)) p le_rfl (fun j u q _ hv => by
    obtain rfl := check_val.1 hv
    exact ⟨⟨_, rfl⟩, f.lt_iff_lt.2 (hZ (e j).2)⟩) p le_rfl
  subst hw'
  refine ⟨w', f.lt_iff_lt.1 hw, fun z hz => f.lt_iff_lt.1 ?_⟩
  have h2 := h1 (e.symm ⟨z, hz⟩) (f z) r le_rfl (check_val.2 (by simp))
  exact h2

/-! #### Genericity -/

theorem frc_genF [WellFoundedLT L] (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (f : W ↪o K) (pt : Finset W → L → B) (hpt : IsFrame pt) (p : Cond B #L) :
    Frc p (genF (V := Nm (Cond B #L)) (bitName hL.aleph0_le) (range f) fun v x => pt (pull f v) x) := by
  classical
  rintro y q₀ hq₀ ⟨η, rfl⟩ q₁ hq₁ hlim b z q₂ hq₂ hz d r q₃ hq₃
  have hη := highCof_of_frc f hlim
  obtain ⟨q₄, hq₄, z₀, hz₀⟩ := closed_decide hL (hLi b) z q₃
  have h1 : ∀ j, z₀ j ∈ range f ∧ z₀ j ≠ f η := fun j => hz j (z₀ j) q₄ (hq₄.trans hq₃) (val_of_forces (hz₀ j))
  let Z : Set W := f ⁻¹' range z₀
  have hZ : #Z < #L := (mk_preimage_of_injective _ _ f.injective).trans_lt (mk_range_le.trans_lt (hLi b))
  have hηZ : η ∉ Z := fun ⟨j, hj⟩ => (h1 j).2 hj
  -- the part of `r` that matters is decided
  let J : Type u := {v : Finset W // (v : Set W) ⊆ insert η Z} × Iio d
  have hJ : #J < #L := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_lt_of_lt hL.aleph0_le (Frames.mk_finsets_lt hL.aleph0_le
      (mk_insert_le.trans_lt (add_lt_of_lt hL.aleph0_le hZ (one_lt_aleph0.trans_le hL.aleph0_le)))) (hLi d)
  obtain ⟨q₅, hq₅, r₀, hr₀⟩ := closed_decide hL hJ (fun j => r (j.1.1.map f.toEmbedding, j.2.1)) q₄
  obtain ⟨q₆, hq₆, w, hw, hpos, hdec⟩ := forces_isGen hL hLi pt hpt η hη Z hηZ hZ d
    (fun v x => ∃ h : (v : Set W) ⊆ insert η Z ∧ x < d, (r₀ (⟨v, h.1⟩, ⟨x, h.2⟩)).down = true) q₅
  refine ⟨q₆, hq₆.trans (hq₅.trans hq₄), f w, ⟨⟨w, rfl⟩, f.lt_iff_lt.2 hw⟩, fun j u r₁ hr₁ hv => ?_, fun v r₁ hr₁ (hvc : v.card ≤ 2) r₂ hr₂ hvz x r₃ hr₃ (hx : x < d) => ?_⟩
  · obtain rfl : z₀ j = u := hv r₁ le_rfl _ ((z j).mono (hr₁.trans (hq₆.trans hq₅)) (hz₀ j))
    obtain ⟨ζ, hζ⟩ := (h1 j).1
    have hζZ : ζ ∈ Z := ⟨j, hζ.symm⟩
    change z₀ j ≠ f w ∧ (z₀ j < f w ↔ z₀ j < f η)
    rw [← hζ, f.lt_iff_lt, f.lt_iff_lt]
    exact ⟨fun he => hpos.1 (f.injective he ▸ hζZ), hpos.2 ζ hζZ⟩
  · have hvZ : ∀ u ∈ v, u = f η ∨ u ∈ range z₀ := by
      intro u hu
      by_cases he : u = f η
      · exact Or.inl he
      · obtain ⟨r₄, hr₄, j, hv⟩ := hvz u r₂ le_rfl ⟨hu, he⟩ r₂ le_rfl
        exact Or.inr ⟨j, hv r₄ le_rfl _ ((z j).mono (hr₄.trans (hr₂.trans (hr₁.trans (hq₆.trans hq₅)))) (hz₀ j))⟩
    have hvr : (v : Set K) ⊆ range f := by
      intro u hu
      rcases hvZ u hu with rfl | ⟨j, rfl⟩
      · exact ⟨η, rfl⟩
      · exact (h1 j).1
    have hmap := map_pull f hvr
    have hsub : ((pull f v : Finset W) : Set W) ⊆ insert η Z := by
      intro ζ hζ
      have : f ζ ∈ v := by simpa [pull] using hζ
      rcases hvZ _ this with h | h
      · exact Or.inl (f.injective h)
      · exact Or.inr h
    have hcard : (pull f v).card ≤ 2 := by rw [← hmap, Finset.card_map] at hvc; exact hvc
    have h2 := hdec (pull f v) hsub hcard x hx
    have h3 : r₃ ≤ q₆ := hr₃.trans (hr₂.trans hr₁)
    refine forced_ex_of (r₀ (⟨pull f v, hsub⟩, ⟨x, hx⟩)) ⟨val_of_forces ((bitName _ _).mono h3 ?_), val_of_forces ((r _).mono (h3.trans hq₆) ?_)⟩
    · refine bitName_forces _ ?_
      change q₆.Dec (pt (pull f (insert (f w) v)) x) _
      rw [pull_insert]
      exact ⟨h2.1, h2.2.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨hsub, hx⟩, h⟩⟩⟩
    · have h4 := hr₀ (⟨pull f v, hsub⟩, ⟨x, hx⟩)
      simp only [hmap] at h4
      exact h4

/-! #### The step -/

/-- The evaluation of the property `ForcesCaptures`. -/
theorem frc_capF (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (f : W ↪o K) (pt : Finset W → L → B) (F : Finset K × L → PName (Cond B #L) L)
    (hcap : ForcesCaptures pt fun t a => F (t.map f.toEmbedding, a)) (p : Cond B #L) :
    Frc p (capF (V := Nm (Cond B #L)) (bitName hL.aleph0_le) (range f) (fun v x => pt (pull f v) x) F) := by
  classical
  rintro y t q₀ hq₀ ⟨⟨η, rfl⟩, ht, hyt, htc⟩ a q₁ hq₁
  have hmap := map_pull f ht
  have hηt : η ∉ pull f t := fun h => hyt (by simpa [pull] using h)
  have htc' : (pull f t).card ≤ 2 := by rw [← Finset.card_map f.toEmbedding, hmap]; exact htc
  obtain ⟨q₂, hq₂, d, hd⟩ := hcap η (pull f t) hηt htc' a q₁
  refine ⟨q₂, hq₂, d, ?_⟩
  rintro _ q₃ hq₃ ⟨⟨w, rfl⟩, hpos⟩ q₄ hq₄ hcl q₅ hq₅
  have hpos' : SamePos ((pull f t : Finset W) : Set W) w η := by
    refine ⟨fun h => hpos.1 (by simpa [pull] using h), fun ζ hζ => ?_⟩
    have := hpos.2 (f ζ) (by simpa [pull] using hζ)
    rwa [f.lt_iff_lt, f.lt_iff_lt] at this
  -- the bits that must be decided
  let S : Set B := range fun j : ({v // v ∈ (pull f t).powerset} × Iio d) × ULift.{u} Bool => pt (insert (if j.2.down then w else η) j.1.1.1) j.1.2
  have hS : #S < #L := by
    refine mk_range_le.trans_lt ?_
    rw [mk_prod, mk_prod]
    simp only [lift_id]
    have hfin : ∀ (α : Type u) [Finite α], #α < #L := fun α _ => (lt_aleph0_of_finite α).trans_le hL.aleph0_le
    exact mul_lt_of_lt hL.aleph0_le (mul_lt_of_lt hL.aleph0_le (hfin _) (hLi d)) (hfin _)
  obtain ⟨q₆, hq₆, hdom⟩ := exists_dom hL.aleph0_le S hS q₅
  have h64 : q₆ ≤ q₄ := hq₆.trans hq₅
  obtain ⟨q₇, hq₇, b, hb, hb'⟩ := hd w hpos' q₆ (h64.trans (hq₄.trans hq₃)) (fun v hv x hx => by
    have hwS : pt (insert w v) x ∈ q₆.dom := hdom ⟨((⟨v, Finset.mem_powerset.2 hv⟩, ⟨x, hx⟩), ⟨true⟩), rfl⟩
    have hyS : pt (insert η v) x ∈ q₆.dom := hdom ⟨((⟨v, Finset.mem_powerset.2 hv⟩, ⟨x, hx⟩), ⟨false⟩), rfl⟩
    refine ⟨_, ⟨hwS, Iff.rfl⟩, hyS, ?_⟩
    have hvt : v.map f.toEmbedding ⊆ t := by
      intro u hu
      obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_map.1 hu
      simpa [pull] using hv hζ
    obtain ⟨q₈, hq₈, s, h1, h2⟩ := hcl (v.map f.toEmbedding) q₆ h64 hvt x q₆ le_rfl hx q₆ le_rfl
    have h1 := h1 q₈ le_rfl ⟨decide (q₆.val (pt (insert w v) x))⟩ ((bitName _ _).mono hq₈ (bitName_forces _ (by
      change q₆.Dec (pt (pull f (insert (f w) (v.map f.toEmbedding))) x) _
      rw [pull_insert, pull_map]
      exact ⟨hwS, by simp⟩)))
    have h2 := h2 q₈ le_rfl ⟨decide (q₆.val (pt (insert η v) x))⟩ ((bitName _ _).mono hq₈ (bitName_forces _ (by
      change q₆.Dec (pt (pull f (insert (f η) (v.map f.toEmbedding))) x) _
      rw [pull_insert, pull_map]
      exact ⟨hyS, by simp⟩)))
    have h3 := h2.trans h1.symm
    simpa only [ULift.up_inj, decide_eq_decide] using h3)
  refine ⟨q₇, hq₇.trans hq₆, b, ?_, ?_⟩
  · change (F ((insert w (pull f t)).map f.toEmbedding, a)).forces q₇ b at hb
    rw [Finset.map_insert, hmap] at hb
    exact val_of_forces hb
  · change (F ((insert η (pull f t)).map f.toEmbedding, a)).forces q₇ b at hb'
    rw [Finset.map_insert, hmap] at hb'
    exact val_of_forces hb'

/-- The ground-model data: all pairs of an embedding of `W n` into `K` and a frame on `W n`. -/
noncomputable def frameSystems (K L B : Type u) [LinearOrder K] (W : ℕ → Type u) [∀ n, LinearOrder (W n)] : Systems K L B where
  Fr n := frames K L B (W n)
  X _ σ := range σ.1.1
  pt _ σ v x := σ.1.2 (pull σ.1.1 v) x

/-- **The field `step`.** For every name `F` of a function there is a system in the next set that captures it. -/
theorem frc_stepF [WellFoundedLT L] (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    {W : ℕ → Type u} [∀ n, LinearOrder (W n)] [∀ n, WellFoundedLT (W n)] {ν : ℕ → Cardinal.{u}} (hν : ∀ n, (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ #L ≤ ν n)
    (hνν : ∀ n, expn (ν n) 5 ≤ ν (n + 1)) (hW : ∀ n, #(W n) = Order.succ (ν n)) (hWi : ∀ n, ∀ a : W n, #(Iio a) < #(W n))
    (n : ℕ) (σ : (frameSystems K L B W).Fr (n + 1)) (p : Cond B #L) :
    Frc p (stepF (V := Nm (Cond B #L)) (frameSystems K L B W) (bitName hL.aleph0_le) n σ) := by
  classical
  intro F
  obtain ⟨s', hs', i, hi, hlim, hext, hcap⟩ := ground_step hL hω hLi hLs (hν n) (hνν n) (hW (n + 1)) (hWi (n + 1)) (hW n) (hWi n) σ.1 σ.2 fun t a => F (t, a)
  refine forced_ex_of (⟨s', hs'⟩ : (frameSystems K L B W).Fr n) ⟨?_, ?_, frc_capF hL hLi s'.1 s'.2 F hcap p⟩
  · rintro _ q hq ⟨ξ, rfl⟩
    obtain ⟨η, hη, h⟩ := hlim ξ
    change Frc q (chk (s'.1 ξ ∈ range σ.1.1)) ∧ Frc q (limF _ L (range σ.1.1) (s'.1 ξ))
    rw [h]
    exact ⟨⟨η, rfl⟩, frc_limF hL hLi σ.1.1 hη q⟩
  · refine forced_exF_of (fun z => check _ (i z.1.down z.2)) ⟨fun m x x' z q _ h1 r hr h2 => ?_, fun v q _ hv x z r _ hz => ?_⟩
    · exact hi m.down ((check_val.1 h2).symm ▸ (check_val.1 h1))
    · obtain ⟨hv, hvc⟩ := hv
      obtain rfl := check_val.1 hz
      have h1 : (v : Set K) ⊆ range σ.1.1 := by
        intro u hu
        obtain ⟨ξ, rfl⟩ := hv hu
        obtain ⟨η, -, h⟩ := hlim ξ
        exact ⟨η, h.symm⟩
      have h2 := map_pull s'.1 hv
      have h3 : (pull s'.1 v).card = v.card := by rw [← Finset.card_map s'.1.toEmbedding, h2]
      have h4 := hext (pull s'.1 v) (pull σ.1.1 v) (h3.trans_le hvc) ((map_pull σ.1.1 h1).trans h2.symm) x
      rw [h3] at h4
      exact h4

/-- The cardinals `ν₀ = 2 ^ 2 ^ lam` and `ν_{n+1}`, the fifth iterated exponential of `ν_n`. -/
noncomputable def nu (c : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ c
  | n + 1 => expn (nu c n) 5

/-- The well-order of type `(ν_n)⁺`. The Cohen forcing adds a function from `cohenW lam 3` to `2`, with conditions of size less than `lam`. -/
abbrev cohenW (c : Cardinal.{u}) (n : ℕ) : Type u := (Order.succ (nu c n)).ord.ToType

/-- **Applied in `V₀`.** Let `lam = #L` be regular, uncountable and a strong limit. Every Cohen condition forces `PhiV K L B D`, where `K = B = cohenW lam 3`, and `D` is given
by all pairs of an embedding of `cohenW lam n` into `K` and a frame on `cohenW lam n`. -/
theorem forced_PhiV [WellFoundedLT L] (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    (PhiV (cohenW #L 3) L (cohenW #L 3) (frameSystems (cohenW #L 3) L (cohenW #L 3) (cohenW #L))).Forced (Cond (cohenW #L 3) #L) := by
  have hνν : ∀ n, expn (nu #L n) 5 ≤ nu #L (n + 1) := fun n => le_rfl
  have hle : ∀ n, nu #L n ≤ nu #L (n + 1) := fun n =>
    (cantor _).le.trans ((cantor _).le.trans ((cantor _).le.trans ((cantor _).le.trans (cantor _).le)))
  have hν : ∀ n, (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ #L ≤ nu #L n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hle n)
  have hLν : ∀ n, #L < nu #L n := fun n => (cantor _).trans ((cantor _).trans_le (hν n))
  have hW : ∀ n, #(cohenW #L n) = Order.succ (nu #L n) := fun n => mk_ord_toType _
  have hWi : ∀ n, ∀ a : cohenW #L n, #(Iio a) < #(cohenW #L n) := fun n a => mk_Iio_lt a (by rw [hW, Ordinal.type_toType])
  have hWr : ∀ n, (#(cohenW #L n)).IsRegular := fun n => by rw [hW]; exact isRegular_succ (hω.le.trans (hLν n).le)
  have hLW : ∀ n, #L < #(cohenW #L n) := fun n => by rw [hW]; exact (hLν n).trans (Order.lt_succ _)
  have hrow : #(cohenW #L 3 × L) ≤ #(cohenW #L 3) := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le (hWr 3).aleph0_le le_rfl (hLW 3).le
  obtain ⟨row⟩ := hrow
  refine fun p => ⟨frc_wfF p, frc_wfF p, frc_boundF hL hLi p, frc_uncF hω p, frc_powF hL hLi hLs p, frc_rowsF_bit hL.aleph0_le row p,
    forced_exF_of (bitName hL.aleph0_le) ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨s, hs⟩ := frames_nonempty (K := cohenW #L 3) (L := L) (B := cohenW #L 3) (hWr 3).aleph0_le (hWi 3) le_rfl le_rfl (hLW 3).le
    exact forced_ex_of (⟨s, hs⟩ : (frameSystems (cohenW #L 3) L (cohenW #L 3) (cohenW #L)).Fr 3) trivial
  · intro n σ
    refine ⟨frc_genF hL hLi σ.1.1 σ.1.2 σ.2 p, ?_⟩
    have : Nonempty (cohenW #L n.down) := mk_ne_zero_iff.1 (hWr n.down).pos.ne'
    obtain ⟨y, -, hy⟩ := exists_highCof_gt hL hLi (hWr n.down) (hWi n.down) (hLW n.down) (Classical.arbitrary (cohenW #L n.down))
    exact forced_ex_of (σ.1.1 y) ⟨⟨y, rfl⟩, frc_limF hL hLi σ.1.1 hy p⟩
  · exact fun n σ => frc_stepF hL hω hLi hLs hν hνν hW hWi n.down σ p

end forced
end Erdos1167
