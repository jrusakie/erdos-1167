import Certificado.Nombres
import FirstOrder.Textbook

/-!
Forcing for the simple fragment, with quantifiers over ordinary names.

A general name need only be a map below the current condition. It can be
too large for the type parameter of the HOAS syntax. Its occurrences in
the body are therefore passed its small *application relation*, computed
with the ordinary forcing of the object formula for a graph edge. No
selection of names is made in a generic extension.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176 Erdos1176.Force Erdos1176.Force.Fn Erdos1176.Force.Tk
open Function Set
namespace Erdos1167.Certificate.Names
open FO Fm
universe u

noncomputable section

/-- A fixed presentation of each ground set. -/
def code (X : Type u) : X → ZFSet.{u} := Classical.choose (FO.exists_code X)

theorem code_inj (X : Type u) : Injective (code X) :=
  Classical.choose_spec (FO.exists_code X)

abbrev Raw (P X S : Type u) := X → S → P → Prop

variable {P X S : Type u} [PartialOrder P] [OrderTop P]

def readName (X S : Type u) (f : (sys P).Name) : Raw P X S :=
  fun x s p => App p f (chk (code X x)) (chk (code S s))

/-- The semantics of the ground-bounded simple language, with the full
ordinary set-name domain for functions. The fixed propositions in chk
are truth values from the ground structure. -/
def ordinary : Fm (Raw P) → P → Prop
  | .eq f x s => f x s
  | .chk a => fun _ => a
  | .and φ ψ => fun p => ordinary φ p ∧ ordinary ψ p
  | .or φ ψ => fun p => ∀ q ≤ p, ∃ r ≤ q, ordinary φ r ∨ ordinary ψ r
  | .imp φ ψ => fun p => ∀ q ≤ p, ordinary φ q → ordinary ψ q
  | .all φ => fun p => ∀ i, ordinary (φ i) p
  | .ex φ => fun p => ∀ q ≤ p, ∃ r ≤ q, ∃ i, ordinary (φ i) r
  | @Fm.allF _ X S φ => fun p => ∀ q ≤ p, ∀ f : (sys P).Name,
      Maps q f (code X) (code S) → ordinary (φ (readName X S f)) q
  | @Fm.exF _ X S φ => fun p => ∀ q ≤ p, ∃ r ≤ q, ∃ f : (sys P).Name,
      Maps r f (code X) (code S) ∧ ordinary (φ (readName X S f)) r

def Corr (p : P) (X S : Type u) (c : Fm.Nm P X S) (d : Raw P X S) : Prop :=
  ∀ q ≤ p, ∀ x s, (c x).Val q s ↔ d x s q

theorem cover {p : P} {f : (sys P).Name} (h : Maps p f (code X) (code S)) :
    ∃ c : Fm.Nm P X S, Corr p X S c (readName X S f) := by
  obtain ⟨c, hc⟩ := local_graph h (code_inj S)
  exact ⟨c, fun _ hq x s => (applications (code_inj X) (code_inj S) hc hq x s).symm⟩

theorem present (p : P) (c : Fm.Nm P X S) :
    ∃ f : (sys P).Name, Maps p f (code X) (code S) ∧ Corr p X S c (readName X S f) :=
  ⟨graph (code X) (code S) c, maps_graph (code_inj X) (code S) c p,
    fun _ _ _ _ => (app_graph_iff (code_inj X) (code_inj S)).symm⟩

omit [OrderTop P] in
private theorem smaller {p q : P} {c : Fm.Nm P X S} {d : Raw P X S}
    (h : Corr p X S c d) (hq : q ≤ p) : Corr q X S c d :=
  fun _ hr => h _ (hr.trans hq)

def Aligned (p : P) (φ : Fm (Nm P)) (ψ : Fm (Raw P)) : Prop :=
  ∀ q ≤ p, Fm.Rel (Corr q) φ ψ

/-- Agreement below a condition, including both function quantifiers.
The varying comparison relation is necessary for locally typed witnesses. -/
theorem agreement (φ : Fm (Nm P)) :
    ∀ {ψ : Fm (Raw P)} {p : P}, Aligned p φ ψ →
    (φ.forced (fun _ _ c => c) p ↔ ordinary ψ p) := by
  induction φ with
  | eq f x s =>
    intro ψ p h
    cases h p le_rfl with
    | eq _ _ hc => exact hc p le_rfl x s
  | chk a =>
    intro ψ p h
    cases h p le_rfl
    exact Iff.rfl
  | and a b ia ib =>
    intro ψ p h
    cases h p le_rfl with
    | and _ _ =>
      exact and_congr (ia (p := p) (by intro q hq; cases h q hq; assumption))
        (ib (p := p) (by intro q hq; cases h q hq; assumption))
  | or a b ia ib =>
    intro ψ p h
    cases h p le_rfl with
    | or _ _ =>
      simp only [Fm.forced, ordinary]
      refine forall₂_congr fun q hq => exists_congr fun r => and_congr_right fun hr =>
        or_congr (ia ?_) (ib ?_)
      · intro t ht; cases h t (ht.trans (hr.trans hq)); assumption
      · intro t ht; cases h t (ht.trans (hr.trans hq)); assumption
  | imp a b ia ib =>
    intro ψ p h
    cases h p le_rfl with
    | imp _ _ =>
      simp only [Fm.forced, ordinary]
      refine forall₂_congr fun q hq => imp_congr (ia ?_) (ib ?_)
      · intro t ht; cases h t (ht.trans hq); assumption
      · intro t ht; cases h t (ht.trans hq); assumption
  | all a ia =>
    intro ψ p h
    cases h p le_rfl with
    | all _ =>
      simp only [Fm.forced, ordinary]
      refine forall_congr' fun i => ia i ?_
      intro t ht
      cases h t ht with
      | all hh => exact hh i
  | ex a ia =>
    intro ψ p h
    cases h p le_rfl with
    | ex _ =>
      simp only [Fm.forced, ordinary]
      refine forall₂_congr fun q hq => exists_congr fun r => and_congr_right fun hr =>
        exists_congr fun i => ia i ?_
      intro t ht
      cases h t (ht.trans (hr.trans hq)) with
      | ex hh => exact hh i
  | @allF X S a ia =>
    intro ψ p h
    cases h p le_rfl with
    | @allF _ _ _ b _ =>
      have step : ∀ q ≤ p, ∀ c d, Corr q X S c d →
          Aligned q (a c) (b d) := by
        intro q hq c d hc r hr
        cases h r (hr.trans hq) with
        | allF hh => exact hh c d (smaller hc hr)
      constructor
      · intro hφ q hq f hf
        obtain ⟨c, hc⟩ := cover hf
        exact (ia c (step q hq c _ hc)).mp ((hφ c).mono hq)
      · intro hψ c
        obtain ⟨f, hf, hc⟩ := present p c
        exact (ia c (step p le_rfl c _ hc)).mpr (hψ p le_rfl f hf)
  | @exF X S a ia =>
    intro ψ p h
    cases h p le_rfl with
    | @exF _ _ _ b _ =>
      have step : ∀ q ≤ p, ∀ c d, Corr q X S c d →
          Aligned q (a c) (b d) := by
        intro q hq c d hc r hr
        cases h r (hr.trans hq) with
        | exF hh => exact hh c d (smaller hc hr)
      constructor
      · intro hφ q hq
        obtain ⟨r, hr, c, hc⟩ := hφ q hq
        obtain ⟨f, hf, hf'⟩ := present r c
        exact ⟨r, hr, f, hf, (ia c (step r (hr.trans hq) c _ hf')).mp hc⟩
      · intro hψ q hq
        obtain ⟨r, hr, f, hf, hf'⟩ := hψ q hq
        obtain ⟨c, hc⟩ := cover hf
        exact ⟨r, hr, c, (ia c (step r (hr.trans hq) c _ hc)).mpr hf'⟩

theorem closed_agreement (Φ : Fm.Closed.{u}) (p : P) :
    (Φ.fm (Nm P)).forced (fun _ _ c => c) p ↔ ordinary (Φ.fm (Raw P)) p :=
  agreement _ (fun q _ => Φ.uniform (Corr q))

open Cardinal in
theorem cohen_ordinary {L : Type u} [LinearOrder L] [WellFoundedLT L]
    (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    (hLs : ∀ c < #L, 2 ^ c < #L)
    (p : Topped (Textbook.Add (cohenW #L 3) #L)) :
    ordinary ((PhiV (cohenW #L 3) L (cohenW #L 3)
      (frameSystems (cohenW #L 3) L (cohenW #L 3) (cohenW #L))).fm (Raw _)) p := by
  have : Nonempty (Textbook.Add (cohenW #L 3) #L) :=
    ⟨⟨fun _ => none, by simpa using hL.pos⟩⟩
  apply (closed_agreement _ p).mp
  exact forced_topped (Textbook.forced_PhiV_add hL hω hLi hLs) p

end
end Erdos1167.Certificate.Names
