import Erdos1167.Basic

/-!
# Calculus of names

`Val p s` is `p ⊩ τ = s` and `Eqv τ σ p` is `p ⊩ τ = σ`. For a Magidor system, `dec τ a` is the `Q a`-name
that computes `τ` on a measure one set `bset τ a` (pure decision), and `ev ε i` is the name for the value of
the `Q a`-name `ε a`, where `a = c_i` is the `i`-th point of the generic club.
-/

open Cardinal Set
universe u
namespace Erdos1167

namespace PName
variable {P : Type u} [Preorder P] {S S' : Type u}

theorem Val.mono {τ : PName P S} {p q : P} {s : S} (h : τ.Val p s) (hq : q ≤ p) : τ.Val q s :=
  fun r hr s' hs' => h r (hr.trans hq) s' hs'

theorem val_of_forces {τ : PName P S} {p : P} {s : S} (h : τ.forces p s) : τ.Val p s :=
  fun _ hq _ hs' => τ.func hs' (τ.mono hq h)

theorem exists_val (τ : PName P S) (p : P) : ∃ q ≤ p, ∃ s, τ.Val q s := by
  obtain ⟨q, hq, s, hs⟩ := τ.dense p
  exact ⟨q, hq, s, val_of_forces hs⟩

theorem Val.unique {τ : PName P S} {p : P} {s s' : S} (h : τ.Val p s) (h' : τ.Val p s') : s = s' := by
  obtain ⟨q, hq, t, ht⟩ := τ.dense p
  exact (h q hq t ht).symm.trans (h' q hq t ht)

/-- `p ⊩ τ = σ`. -/
def Eqv (τ σ : PName P S) (p : P) : Prop := ∀ q ≤ p, ∀ s, τ.Val q s ↔ σ.Val q s

theorem Eqv.symm {τ σ : PName P S} {p : P} (h : Eqv τ σ p) : Eqv σ τ p :=
  fun q hq s => (h q hq s).symm

theorem Eqv.trans {τ σ ρ : PName P S} {p : P} (h : Eqv τ σ p) (h' : Eqv σ ρ p) : Eqv τ ρ p :=
  fun q hq s => (h q hq s).trans (h' q hq s)

theorem Eqv.mono {τ σ : PName P S} {p q : P} (h : Eqv τ σ p) (hq : q ≤ p) : Eqv τ σ q :=
  fun r hr s => h r (hr.trans hq) s

theorem Eqv.val {τ σ : PName P S} {p : P} {s : S} (h : Eqv τ σ p) (hs : σ.Val p s) : τ.Val p s :=
  (h p le_rfl s).2 hs

/-- If densely many extensions of `p` give a common value to `τ` and `σ`, then `p ⊩ τ = σ`. -/
theorem eqv_of_dense {τ σ : PName P S} {p : P}
    (h : ∀ q ≤ p, ∃ r ≤ q, ∃ s, τ.Val r s ∧ σ.Val r s) : Eqv τ σ p := by
  have key : ∀ {τ σ : PName P S}, (∀ q ≤ p, ∃ r ≤ q, ∃ s, τ.Val r s ∧ σ.Val r s) →
      ∀ q ≤ p, ∀ s, τ.Val q s → σ.Val q s := by
    intro τ σ h q hq s hs q' hq' s' hs'
    obtain ⟨r, hr, t, ht, ht'⟩ := h q' (hq'.trans hq)
    have h1 : t = s := ht.unique (hs.mono (hr.trans hq'))
    have h2 : s' = t := ht' r le_rfl s' (σ.mono hr hs')
    exact h2.trans h1
  refine fun q hq s => ⟨key h q hq s, key (fun q hq => ?_) q hq s⟩
  obtain ⟨r, hr, t, ht, ht'⟩ := h q hq
  exact ⟨r, hr, t, ht', ht⟩

/-- The name for a pair. -/
def pair (τ : PName P S) (σ : PName P S') : PName P (S × S') where
  forces p s := τ.forces p s.1 ∧ σ.forces p s.2
  mono h hs := ⟨τ.mono h hs.1, σ.mono h hs.2⟩
  func h h' := Prod.ext (τ.func h.1 h'.1) (σ.func h.2 h'.2)
  dense p := by
    obtain ⟨q, hq, s, hs⟩ := τ.dense p
    obtain ⟨r, hr, s', hs'⟩ := σ.dense q
    exact ⟨r, hr.trans hq, (s, s'), τ.mono hr hs, hs'⟩

theorem card_le (P S : Type u) [Preorder P] : #(PName P S) ≤ 2 ^ (#P * #S) := by
  have : Function.Injective (fun τ : PName P S => {x : P × S | τ.forces x.1 x.2}) := by
    intro τ σ h
    have h' : τ.forces = σ.forces := by
      funext p s
      have := congrArg (fun A : Set (P × S) => (p, s) ∈ A) h
      simpa using this
    cases τ; cases σ; simp_all
  calc #(PName P S) ≤ #(Set (P × S)) := mk_le_of_injective this
    _ = 2 ^ (#P * #S) := by simp

end PName

open PName

namespace MagidorSystem
variable {L I : Type u} [LinearOrder L] [LinearOrder I] {F : Filter L} (S : MagidorSystem L I F)
variable {X X' : Type u}

/-! ### Safe conditions -/

/-- `p ⊩ a = c_i ∧ C ∖ (a+1) ⊆ A`. -/
def Safe (p : S.M) (a : L) (i : I) (A : Set L) : Prop :=
  A ∈ F ∧ ∃ q : S.Q a, S.idx a q = i ∧ p ≤ S.cond a q A

variable {S}

theorem Safe.mono {p p' : S.M} {a : L} {i : I} {A : Set L} (h : S.Safe p a i A) (hp : p' ≤ p) :
    S.Safe p' a i A :=
  ⟨h.1, h.2.imp fun _ hq => ⟨hq.1, hp.trans hq.2⟩⟩

theorem Safe.weaken {p : S.M} {a : L} {i : I} {A A' : Set L} (h : S.Safe p a i A) (hA' : A' ∈ F)
    (hA : A ∩ Ioi a ⊆ A') : S.Safe p a i A' :=
  ⟨hA', h.2.imp fun _ hq => ⟨hq.1, hq.2.trans (S.cond_le_cond hA' h.1 le_rfl hA)⟩⟩

theorem Safe.subset {p : S.M} {a : L} {i : I} {A A' : Set L} (h : S.Safe p a i A) (hA' : A' ∈ F)
    (hA : A ⊆ A') : S.Safe p a i A' :=
  h.weaken hA' (inter_subset_left.trans hA)

theorem Safe.unique {p : S.M} {a a' : L} {i : I} {A A' : Set L} (h : S.Safe p a i A)
    (h' : S.Safe p a' i A') : a = a' := by
  obtain ⟨hA, q, hq, hp⟩ := h
  obtain ⟨hA', q', hq', hp'⟩ := h'
  exact S.top_unique hA hA' hp hp' (hq.trans hq'.symm)

theorem Safe.lt {p : S.M} {a a' : L} {i i' : I} {A A' : Set L} (h : S.Safe p a i A)
    (h' : S.Safe p a' i' A') (hi : i < i') : a < a' ∧ a' ∈ A := by
  obtain ⟨hA, q, hq, hp⟩ := h
  obtain ⟨hA', q', hq', hp'⟩ := h'
  exact S.top_lt hA hA' hp hp' (by rw [hq, hq']; exact hi)

theorem Safe.inter {p : S.M} {a a' : L} {i i' : I} {A A' : Set L} (h : S.Safe p a i A)
    (h' : S.Safe p a' i' A') (hi : i < i') : S.Safe p a' i' (A ∩ A') := by
  have hlt := (h.lt h' hi).1
  obtain ⟨hA, q, hq, hp⟩ := h
  obtain ⟨hA', q', hq', hp'⟩ := h'
  exact ⟨Filter.inter_mem hA hA', q', hq', S.inter_lt hA hA' hlt hp hp'⟩

/-- The generic filter below `a = c_i` decides every `Q a`-name. -/
theorem Safe.decide {p : S.M} {a : L} {i : I} {A : Set L} (h : S.Safe p a i A)
    (T : PName (S.Q a) X) :
    ∃ p' ≤ p, ∃ q : S.Q a, S.idx a q = i ∧ p' ≤ S.cond a q A ∧ ∃ s, T.forces q s := by
  obtain ⟨hA, q, hq, hp⟩ := h
  obtain ⟨q', hq', ⟨s, hs⟩, p', hp', hle⟩ := S.generic hA hp {r | ∃ s, T.forces r s}
    (fun r _ => by obtain ⟨r', hr', s, hs⟩ := T.dense r; exact ⟨r', hr', s, hs⟩)
  exact ⟨p', hp', q', (S.idx_eq hq').trans hq, hle, s, hs⟩

variable (S)

theorem exists_safe (p : S.M) (i : I) : ∃ p' ≤ p, ∃ a, S.Safe p' a i univ := by
  obtain ⟨p', hp', a, q, hq, hle⟩ := S.exists_level p i
  exact ⟨p', hp', a, Filter.univ_mem, q, hq, hle⟩

/-! ### Pure decision -/

/-- The `Q a`-name that computes `τ`. -/
noncomputable def dec (hX : #X < #L) (τ : PName S.M X) (a : L) : PName (S.Q a) X :=
  (S.pure_decision X hX τ a).choose

/-- The measure one set on which `dec τ a` computes `τ`. -/
noncomputable def bset (hX : #X < #L) (τ : PName S.M X) (a : L) : Set L :=
  (S.pure_decision X hX τ a).choose_spec.choose

theorem bset_mem (hX : #X < #L) (τ : PName S.M X) (a : L) : S.bset hX τ a ∈ F :=
  (S.pure_decision X hX τ a).choose_spec.choose_spec.1

theorem val_of_dec (hX : #X < #L) {τ : PName S.M X} {a : L} {q : S.Q a} {s : X}
    (h : (S.dec hX τ a).forces q s) : τ.Val (S.cond a q (S.bset hX τ a)) s :=
  (S.pure_decision X hX τ a).choose_spec.choose_spec.2 q s h

/-- The value at the point `a = c_i` of the `Q a`-names `ε a`. -/
def ev (ε : ∀ a, PName (S.Q a) X) (i : I) : PName S.M X where
  forces p s := ∃ a, ∃ q : S.Q a, S.idx a q = i ∧ p ≤ S.cond a q univ ∧ (ε a).forces q s
  mono := by
    rintro p p' s h ⟨a, q, hq, hp, hs⟩
    exact ⟨a, q, hq, h.trans hp, hs⟩
  func := by
    rintro p s s' ⟨a, q, hq, hp, hs⟩ ⟨a', q', hq', hp', hs'⟩
    obtain rfl := S.top_unique Filter.univ_mem Filter.univ_mem hp hp' (hq.trans hq'.symm)
    obtain ⟨q'', h1, h2, -⟩ := S.inter_same Filter.univ_mem Filter.univ_mem hp hp'
    exact (ε a).func ((ε a).mono h1 hs) ((ε a).mono h2 hs')
  dense := by
    intro p
    obtain ⟨p', hp', a, h⟩ := S.exists_safe p i
    obtain ⟨p'', hp'', q, hq, hle, s, hs⟩ := h.decide (ε a)
    exact ⟨p'', hp''.trans hp', s, a, q, hq, hle, hs⟩

variable {S}

theorem ev_val {ε : ∀ a, PName (S.Q a) X} {p : S.M} {a : L} {i : I} {A : Set L} {q : S.Q a} {s : X}
    (hA : A ∈ F) (hq : S.idx a q = i) (hp : p ≤ S.cond a q A) (hs : (ε a).forces q s) :
    (S.ev ε i).Val p s :=
  val_of_forces ⟨a, q, hq,
    hp.trans (S.cond_le_cond Filter.univ_mem hA le_rfl (subset_univ _)), hs⟩

theorem val_of_dec' (hX : #X < #L) {τ : PName S.M X} {p : S.M} {a : L} {A : Set L} {q : S.Q a}
    {s : X} (hA : A ∈ F) (hAB : A ⊆ S.bset hX τ a) (hp : p ≤ S.cond a q A)
    (hs : (S.dec hX τ a).forces q s) : τ.Val p s :=
  (S.val_of_dec hX hs).mono
    (hp.trans (S.cond_le_cond (S.bset_mem hX τ a) hA le_rfl (inter_subset_left.trans hAB)))

/-- If the names `τ`, `σ` are computed by the same `Q a`-name and the measure one sets are safe above
`a ∈ C`, then `p ⊩ τ = σ`. -/
theorem Safe.eqv_of_dec (hX : #X < #L) {τ σ : PName S.M X} {p : S.M} {a : L} {i : I} {A : Set L}
    (h : S.Safe p a i A) (hτ : A ⊆ S.bset hX τ a) (hσ : A ⊆ S.bset hX σ a)
    (hd : S.dec hX τ a = S.dec hX σ a) : Eqv τ σ p := by
  refine eqv_of_dense fun q hq => ?_
  obtain ⟨r, hr, q', hq', hle, s, hs⟩ := (h.mono hq).decide (S.dec hX τ a)
  exact ⟨r, hr, s, val_of_dec' hX h.1 hτ hle hs, val_of_dec' hX h.1 hσ hle (hd ▸ hs)⟩

/-- If `τ` is computed by `ε a` at `a = c_i`, then `p ⊩ τ = ev ε i`. -/
theorem Safe.eqv_ev (hX : #X < #L) {τ : PName S.M X} {ε : ∀ a, PName (S.Q a) X} {p : S.M} {a : L}
    {i : I} {A : Set L} (h : S.Safe p a i A) (hτ : A ⊆ S.bset hX τ a)
    (hd : S.dec hX τ a = ε a) : Eqv τ (S.ev ε i) p := by
  refine eqv_of_dense fun q hq => ?_
  obtain ⟨r, hr, q', hq', hle, s, hs⟩ := (h.mono hq).decide (S.dec hX τ a)
  exact ⟨r, hr, s, val_of_dec' hX h.1 hτ hle hs, ev_val h.1 hq' hle (hd ▸ hs)⟩

theorem ev_pair_val {ε : ∀ a, PName (S.Q a) X} {ε' : ∀ a, PName (S.Q a) X'} {i : I} {p : S.M}
    {s : X × X'} (h : (S.ev (fun a => (ε a).pair (ε' a)) i).Val p s) :
    (S.ev ε i).Val p s.1 ∧ (S.ev ε' i).Val p s.2 := by
  constructor
  · rintro q hq s₁ ⟨a, q₀, hq₀, hle, hs₁⟩
    have hsafe : S.Safe q a i univ := ⟨Filter.univ_mem, q₀, hq₀, hle⟩
    obtain ⟨r, hr, q₁, hq₁, hle₁, s', hs'⟩ := hsafe.decide ((ε a).pair (ε' a))
    have h1 : s' = s := h r (hr.trans hq) s' ⟨a, q₁, hq₁, hle₁, hs'⟩
    have h2 : (S.ev ε i).forces r s'.1 := ⟨a, q₁, hq₁, hle₁, hs'.1⟩
    have h3 : (S.ev ε i).forces r s₁ := ⟨a, q₀, hq₀, hr.trans hle, hs₁⟩
    rw [← h1]; exact (S.ev ε i).func h3 h2
  · rintro q hq s₁ ⟨a, q₀, hq₀, hle, hs₁⟩
    have hsafe : S.Safe q a i univ := ⟨Filter.univ_mem, q₀, hq₀, hle⟩
    obtain ⟨r, hr, q₁, hq₁, hle₁, s', hs'⟩ := hsafe.decide ((ε a).pair (ε' a))
    have h1 : s' = s := h r (hr.trans hq) s' ⟨a, q₁, hq₁, hle₁, hs'⟩
    have h2 : (S.ev ε' i).forces r s'.2 := ⟨a, q₁, hq₁, hle₁, hs'.2⟩
    have h3 : (S.ev ε' i).forces r s₁ := ⟨a, q₀, hq₀, hr.trans hle, hs₁⟩
    rw [← h1]; exact (S.ev ε' i).func h3 h2

/-! ### Names for functions on `chi` -/

variable (S)

/-- The name for the function `i ↦ τ i`; it is a name for a ground-model function, because no new
functions on `chi` are added. -/
def seq (hX : #X ≤ 2 ^ #I) (τ : I → PName S.M X) : PName S.M (I → X) where
  forces p f := ∀ i, (τ i).Val p (f i)
  mono h hf i := (hf i).mono h
  func h h' := funext fun i => (h i).unique (h' i)
  dense p := by
    obtain ⟨p', hp', f, hf⟩ := S.no_new X hX τ p
    exact ⟨p', hp', f, hf⟩

variable {S}

theorem seq_val {hX : #X ≤ 2 ^ #I} {τ : I → PName S.M X} {p : S.M} {f : I → X}
    (h : (S.seq hX τ).Val p f) (i : I) : (τ i).Val p (f i) := by
  intro q hq s hs
  obtain ⟨r, hr, f', hf'⟩ := (S.seq hX τ).dense q
  have h1 : f' = f := h r (hr.trans hq) f' hf'
  rw [← h1]
  exact hf' i r le_rfl s ((τ i).mono hr hs)

theorem seq_eqv {hX : #X ≤ 2 ^ #I} {τ τ' : I → PName S.M X} {p : S.M}
    (h : Eqv (S.seq hX τ) (S.seq hX τ') p) (i : I) : Eqv (τ i) (τ' i) p := by
  refine eqv_of_dense fun q hq => ?_
  obtain ⟨r, hr, f, hf⟩ := (S.seq hX τ).exists_val q
  exact ⟨r, hr, f i, seq_val hf i, seq_val ((h r (hr.trans hq) f).1 hf) i⟩

end MagidorSystem
end Erdos1167
