/- Adapted for #1167 from jrusakie/erdos-1176, revision aebbeadb3e40f85d37f23c5462c4382b608ce089.
   Original lean/Puente/NoQ.lean, Apache 2.0. Audit development (Claude Opus 5.6).
   Only general set-theoretic material retained. Imports use the shared
   membership language and omit the problem-specific graph argument. -/
import Puente.LecturaBase
import Puente.Numeros

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.ForcingQuotient
open Erdos1176.Sent

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {γ : Type} [Cod M γ]

/-! ### The extension as a model -/

noncomputable instance extModel {G : GenericFilter P} [h : Fact (Gen M G)] : SetModel (Ext M G) := ⟨EN G, models_N h.out⟩

section
variable {G : GenericFilter P} [hG : Fact (Gen M G)]

theorem mem_vl {τ : M} {x : Ext M G} : x ε vl G τ ↔ ∃ ρ, ∃ r : P, Ch τ ρ r ∧ Gm G r ∧ x = vl G ρ := vl_mem_iff hG.out

theorem vl_mem_vl {σ τ : M} : vl G σ ε vl G τ ↔ ∃ p, Gm G p ∧ MemF p σ τ := vl_mem'

theorem upair_vl (σ τ : M) : upair (vl G σ) (vl G τ) = vl G (upN P σ τ) :=
  (eq_upair_iff.2 fun _ => mem_upN hG.out).symm

theorem pr_vl (σ τ : M) : pr (vl G σ) (vl G τ) = vl G (opN P σ τ) := by
  unfold opN; rw [← upair_vl, ← upair_vl, ← upair_vl]; rfl

theorem mem_full' {A : M} {x : Ext M G} : x ε vl G (full P A) ↔ ∃ π, π ε A ∧ x = vl G π := mem_full hG.out

/-- Values of the names of the natural numbers. -/
theorem vl_num_zero : vl G (numN M P Om.zero) = emp := by
  rw [numN_zero]
  exact set_ext fun x => ⟨fun h => (not_mem_empN hG.out x h).elim, fun h => (not_mem_emp x h).elim⟩

theorem vl_num_succ (n : Om M) : vl G (numN M P (Om.succ n)) = suc (vl G (numN M P n)) := by
  rw [numN_succ]
  exact set_ext fun x => (mem_sucN hG.out).trans (mem_suc (M := Ext M G)).symm

variable (P) in
/-- The name of `ω`. -/
noncomputable def omN : M := full P (img (numN M P))

theorem mem_omN {x : Ext M G} : x ε vl G (omN P) ↔ ∃ n, x = vl G (numN M P n) := by
  unfold omN; rw [mem_full']
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨n, rfl⟩ := (mem_img numN_df).1 h
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨_, (mem_img numN_df).2 ⟨n, rfl⟩, rfl⟩

theorem vl_omN : vl G (omN (M := M) P) = omega (Ext M G) := by
  refine set_ext fun x => ⟨fun hx => ?_, fun hx => mem_omega.1 hx _ ⟨?_, fun y hy => ?_⟩⟩
  · by_contra hn
    -- a member of least rank outside `ω`
    obtain ⟨S, hS⟩ := sep' (M := Ext M G) (p := fun x => ¬ x ε omega (Ext M G)) (by fun_prop) (vl G (omN P))
    obtain ⟨y, hy, hy'⟩ := foundation' ⟨x, (hS x).2 ⟨hx, hn⟩⟩
    obtain ⟨h1, h2⟩ := (hS y).1 hy
    obtain ⟨n, rfl⟩ := mem_omN.1 h1
    rcases Om.cases n with rfl | ⟨k, rfl⟩
    · rw [vl_num_zero] at h2; exact h2 isInd_omega.1
    · rw [vl_num_succ] at h2 hy'
      refine hy' _ (mem_suc.2 (Or.inr rfl)) ((hS _).2 ⟨mem_omN.2 ⟨k, rfl⟩, fun h => h2 (isInd_omega.2 _ h)⟩)
  · exact mem_omN.2 ⟨Om.zero, vl_num_zero.symm⟩
  · obtain ⟨n, rfl⟩ := mem_omN.1 hy
    exact mem_omN.2 ⟨Om.succ n, (vl_num_succ n).symm⟩

theorem vl_num_mem (n : Om M) : vl G (numN M P n) ε omega (Ext M G) := by
  rw [← vl_omN (M := M)]; exact mem_omN.2 ⟨n, rfl⟩

theorem vl_num_inj {m n : Om M} (h : vl G (numN M P m) = vl G (numN M P n)) : m = n := by
  have key : ∀ {m n : Om M}, m < n → vl G (numN M P m) ε vl G (numN M P n) := by
    intro m n hmn
    have h2 := numN_df (M := M) (P := P)
    -- `m < n` puts the name of `m` into the name of `n`
    obtain ⟨p, hp⟩ := Gm.ne G
    have h3 : ∀ n, m < n → ∀ p : P, MemF p (numN M P m) (numN M P n) := by
      refine Om.ind (p := fun n => m < n → ∀ p : P, MemF p (numN M P m) (numN M P n)) (by fun_prop)
        (fun h => (Om.not_lt_zero m h).elim) fun n ih h p => ?_
      have hc : ∀ {π : M} {r : P}, Ch (sucN P (numN M P n)) π r ↔ Ch (numN M P n) π r ∨ π = numN M P n := by
        obtain ⟨A, hA⟩ := sucN_bd (P := P) (numN M P n)
        exact ch_nm (R := fun π (r : P) => Ch (numN M P n) π r ∨ π = numN M P n) (by fun_prop) A hA
      rw [numN_succ]
      rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 h) with h | rfl
      · intro q hq
        obtain ⟨q', h1, ρ, s, h2, h3, h4⟩ := ih h p q hq
        exact ⟨q', h1, ρ, s, hc.2 (Or.inl h2), h3, h4⟩
      · exact MemF.of_ch (hc.2 (Or.inr rfl)) le_rfl
    exact vl_mem_vl.2 ⟨p, hp, h3 n hmn p⟩
  rcases lt_trichotomy m n with h1 | h1 | h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim
  · exact h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim

end

/-! ### Names of the members of `W` -/

variable {W : Type} [Cod M W] [Small M W] [LinearOrder W] [hW : IWO M W]

omit [Preorder P] hP in
variable (M P W) in
theorem chk_ex : ∃ c : W → M, Df M c ∧ ∀ a π (r : P), Ch (c a) π r ↔ ∃ b, b < a ∧ π = c b := by
  let H : W → Fn M W M → M := fun a F => nm (fun π (_ : P) => ∃ b, b < a ∧ π = F b)
  have hl := hW.wo.df
  have hb : ∀ (z : W × Fn M W M) (π : M) (_ : P), (∃ b, b < z.1 ∧ π = z.2 b) → π ε img z.2 := by
    rintro z _ _ ⟨b, _, rfl⟩; exact (mem_img z.2.df).2 ⟨b, rfl⟩
  have h1 : Df M (fun x : ((W × Fn M W M) × M × P) × W => x.2 < x.1.1.1) :=
    hl.comp (f := fun x : ((W × Fn M W M) × M × P) × W => (x.2, x.1.1.1)) (by fun_prop)
  have hH : Df M (fun z : W × Fn M W M => H z.1 z.2) :=
    Df.nm (R := fun (z : W × Fn M W M) π (_ : P) => ∃ b, b < z.1 ∧ π = z.2 b) (by fun_prop) (fun z => img z.2) hb
  obtain ⟨c, hc, h⟩ := hW.wo.rec_ex (β := M) emp hH
  refine ⟨c, hc, fun a π r => ?_⟩
  obtain ⟨hc', e⟩ := h a
  have h2 : Ch (c a) π r ↔ ∃ b, b < a ∧ π = cut (fun a b : W => a < b) emp a c b := by
    rw [e]
    refine ch_nm (R := fun π (_ : P) => ∃ b, b < a ∧ π = cut (fun a b : W => a < b) emp a c b) ?_ (img (cut (fun a b : W => a < b) emp a c)) ?_
    · have h3 : Df M (fun x : (M × P) × W => x.2 < a) :=
        hl.comp (f := fun x : (M × P) × W => (x.2, a)) (by fun_prop)
      have h4 : Df M (fun x : (M × P) × W => cut (fun a b : W => a < b) emp a c x.2) :=
        hc'.comp (f := fun x : (M × P) × W => x.2) (by fun_prop)
      fun_prop
    · rintro _ _ ⟨b, _, rfl⟩; exact (mem_img hc').2 ⟨b, rfl⟩
  rw [h2]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  have : cut (fun a b : W => a < b) emp a c b = c b := by unfold cut; simp [hb]
  rw [this]

variable (M P) in
/-- The name of the member `a` of `W`; its value is the set of the values of the smaller ones. -/
noncomputable def chk (a : W) : M := (chk_ex M P W).choose a
omit [Preorder P] hP in
theorem chk_df : Df M (chk M P : W → M) := (chk_ex M P W).choose_spec.1
omit [Preorder P] hP in
theorem ch_chk {a : W} {π : M} {r : P} : Ch (chk M P a) π r ↔ ∃ b, b < a ∧ π = chk M P b :=
  (chk_ex M P W).choose_spec.2 a π r

variable (M P W) in
/-- The name of `W`. -/
noncomputable def wN : M := full P (img (chk M P : W → M))

variable {G : GenericFilter P} [hG : Fact (Gen M G)]

theorem mem_chk {a : W} {x : Ext M G} : x ε vl G (chk M P a) ↔ ∃ b, b < a ∧ x = vl G (chk M P b) := by
  rw [mem_vl]
  constructor
  · rintro ⟨π, r, h, _, rfl⟩
    obtain ⟨b, hb, rfl⟩ := ch_chk.1 h
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨p, hp⟩ := Gm.ne G
    exact ⟨_, p, ch_chk.2 ⟨b, hb, rfl⟩, hp, rfl⟩

theorem mem_wN {x : Ext M G} : x ε vl G (wN M P W) ↔ ∃ a : W, x = vl G (chk M P a) := by
  unfold wN; rw [mem_full']
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨n, rfl⟩ := (mem_img chk_df).1 h
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨_, (mem_img chk_df).2 ⟨n, rfl⟩, rfl⟩

theorem vl_chk_inj {a b : W} (h : vl G (chk M P a) = vl G (chk M P b)) : a = b := by
  have key : ∀ {a b : W}, a < b → vl G (chk M P a) ε vl G (chk M P b) := fun h => mem_chk.2 ⟨_, h, rfl⟩
  rcases lt_trichotomy a b with h1 | h1 | h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim
  · exact h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim

end

end Puente
