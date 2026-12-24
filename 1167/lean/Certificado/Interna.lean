import Certificado.Sentencia
import Certificado.Logica
import FirstOrder.Controls

/-!
Semantic boundary for both relative consistencies. All quantification in
the readings of the two sentences is over **elements**. In particular no
function from the ambient Lean universe is substituted for an internal
family of subsets. No well-foundedness or standardness of a model occurs.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula
namespace Erdos1167.Certificate.Internal
open FO.Controls Erdos1167.Certificate.Measure
variable {M : Type*} (E : M → M → Prop)

def Maps (f x y : M) : Prop :=
  FunOn E f x ∧ ∀ i j, E i x → Edge E f i j → E j y

def UltrafilterOn (P U : M) : Prop :=
  E P U ∧
  (∀ Y, E Y U → Sub E Y P ∧ ∃ x, E x Y) ∧
  (∀ Y, E Y U → ∀ Z, Sub E Y Z → Sub E Z P → E Z U) ∧
  (∀ Y, E Y U → ∀ Z, E Z U → ∃ B, E B U ∧ Sub E B Y ∧ Sub E B Z) ∧
  ∀ Y, Sub E Y P → E Y U ∨ ∃ Z, E Z U ∧ ∀ x, E x Z → ¬ E x Y

def NormalFine (K X P U : M) : Prop :=
  UltrafilterOn E P U ∧
  (∀ D, Sub E D U → ¬ Le E K D → ∃ B, E B U ∧ ∀ Y, E Y D → Sub E B Y) ∧
  (∃ B, E B U ∧ ∀ x, E x B → ¬ Le E K x) ∧
  (∀ i, E i X → ∃ B, E B U ∧ ∀ x, E x B → E i x) ∧
  ∀ f, Maps E f X U → ∃ B, E B U ∧ ∀ x, E x B → ∀ i, E i x →
    ∀ Y, Edge E f i Y → E x Y

def Supercompact (K : M) : Prop :=
  (∃ w, IsOmega E w ∧ ¬ Le E K w) ∧
  ∀ X, ∃ P, IsPow E P X ∧ ∃ U, NormalFine E K X P U

variable {n : ℕ} (v : Fin n → M)
theorem maps_iff (f x y : Fin n) : Realize E v (mapsTo f x y) ↔ Maps E (v f) (v x) (v y) := by
  simp only [mapsTo, Maps, realize_rename, Realize, realize_functionOn, realize_edge]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem ultra_iff (P U : Fin n) : Realize E v (ultra P U) ↔ UltrafilterOn E (v P) (v U) := by
  simp only [ultra, UltrafilterOn, Formula.neg, realize_rename, Realize, realize_bAll,
    realize_bEx, realize_subset, nonempty]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem measure_iff (K X P U : Fin n) :
    Realize E v (onSet K X P U) ↔ NormalFine E (v K) (v X) (v P) (v U) := by
  simp only [onSet, NormalFine, ultra_iff, complete, small, fine, normal, Formula.neg,
    realize_rename, Realize, realize_bAll, realize_bEx, realize_injects, realize_subset,
    maps_iff, realize_edge]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem sc_iff : Realize E Fin.elim0 SC ↔ ∃ K, Supercompact E K := by
  simp only [SC, Supercompact, global, Formula.neg, realize_rename, Realize, realize_isOmega,
    realize_injects, realize_isPow, measure_iff]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]
  exact ⟨fun ⟨K,w,hw,hk,h⟩ => ⟨K,⟨w,hw,hk⟩,h⟩,
    fun ⟨K,⟨w,hw,hk⟩,h⟩ => ⟨K,w,hw,hk,h⟩⟩

/-- Every variable, including r and the colouring F in Arrow, is internal. -/
def Partition : Prop :=
  ∀ w, IsOmega E w → ∀ r, E r w → Two E r → ∀ t, IsSucc E t r →
  ∀ L, Le E w L → ∀ I, Two E I → ∀ k, FunOn E k I →
    (∀ i b, Edge E k i b → Le E t b) → ∀ P, IsPow E P L →
      FO.Controls.Arrow E (Le1 E) P t I k → FO.Controls.Arrow E (Le E) L r I k

theorem q_iff : Realize E Fin.elim0 FO.Q ↔ Partition E := realize_Q E

/-- External list of standard axioms and schemes. Quantification over
parameters is internal. Equality is actual equality of model elements. -/
structure ZFC : Prop where
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  empty : ∃ a, ∀ x, ¬ E x a
  pair : ∀ a b, ∃ p, ∀ z, E z p ↔ (z = a ∨ z = b)
  union : ∀ A, ∃ U, ∀ x, E x U ↔ ∃ y, E y A ∧ E x y
  power : ∀ A, ∃ P, ∀ x, E x P ↔ ∀ z, E z x → E z A
  infinity : ∃ I, (∃ e, E e I ∧ ∀ x, ¬ E x e) ∧
    ∀ x, E x I → ∃ s, E s I ∧ ∀ z, E z s ↔ (E z x ∨ z = x)
  foundation : ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a
  sep : ∀ {m} (φ : Formula (m + 1)) (v : Fin m → M) (a : M), ∃ b,
    ∀ x, E x b ↔ E x a ∧ Realize E (Fin.snoc v x) φ
  repl : ∀ {m} (φ : Formula (m + 2)) (v : Fin m → M) (a : M),
    (∀ x, E x a → ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) φ ∧
      ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) φ → z = y) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Realize E (Fin.snoc (Fin.snoc v x) y) φ
  choice : ∀ A, (∀ a, E a A → ∃ x, E x a) → ∃ f, FunOn E f A ∧
    ∀ a, E a A → ∃ y, Edge E f a y ∧ E y a

theorem zfc_iff : Models E (SetLanguage.ZF ∪ {AC}) ↔ ZFC E := by
  constructor
  · intro h
    have H : ∀ {φ}, IsZFAxiom φ → Realize E Fin.elim0 φ :=
      fun hφ => h _ (.inl hφ)
    exact ⟨(realize_extensionality E).mp (H .extensionality),
      (realize_emptySet E).mp (H .emptySet), (realize_pairing E).mp (H .pairing),
      (realize_union E).mp (H .union), (realize_powerSet E).mp (H .powerSet),
      (realize_infinity E).mp (H .infinity), (realize_foundation E).mp (H .foundation),
      fun φ => (FO.Controls.realize_separation E φ).mp (H (.separation φ)),
      fun φ => (FO.Controls.realize_replacement E φ).mp (H (.replacement φ)),
      (realize_AC E).mp (h _ (.inr rfl))⟩
  · rintro h φ (hφ | hφ)
    · change IsZFAxiom φ at hφ
      cases hφ with
      | extensionality => exact (realize_extensionality E).mpr h.ext
      | emptySet => exact (realize_emptySet E).mpr h.empty
      | pairing => exact (realize_pairing E).mpr h.pair
      | union => exact (realize_union E).mpr h.union
      | powerSet => exact (realize_powerSet E).mpr h.power
      | infinity => exact (realize_infinity E).mpr h.infinity
      | foundation => exact (realize_foundation E).mpr h.foundation
      | separation φ => exact (FO.Controls.realize_separation E φ).mpr (h.sep φ)
      | replacement φ => exact (FO.Controls.realize_replacement E φ).mpr (h.repl φ)
    · rw [Set.mem_singleton_iff.mp hφ]
      exact (realize_AC E).mpr h.choice

/-- Nonemptiness follows from a displayed axiom. -/
theorem zfc_inhabited (h : ZFC E) : Nonempty M := h.empty.elim
  (fun x _ => ⟨x⟩)

def World (A : ∀ {D : Type}, (D → D → Prop) → Prop) : Prop :=
  ∃ (D : Type) (_ : Countable D) (e : D → D → Prop), ZFC e ∧ A e

theorem world_iff (φ : Sentence) (A : ∀ {D : Type}, (D → D → Prop) → Prop)
    (h : ∀ {D : Type} (e : D → D → Prop), Realize e Fin.elim0 φ ↔ A e) :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {φ}) ↔ World A := by
  rw [Completeness.consistent_iff_has_countable_model]
  constructor
  · rintro ⟨D,_,hc,e,he⟩
    exact ⟨D,hc,e,(zfc_iff e).mp (fun _ hψ => he _ (Or.inl hψ)),
      (h e).mp (he _ (Or.inr rfl))⟩
  · rintro ⟨D,hc,e,hz,ha⟩
    refine ⟨D,zfc_inhabited e hz,hc,e,?_⟩
    rintro ψ (hψ|hψ)
    · exact (zfc_iff e).mpr hz _ hψ
    · rw [Set.mem_singleton_iff.mp hψ]
      exact (h e).mpr ha

theorem positive_world :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {FO.Q}) ↔ World (@Partition) :=
  world_iff FO.Q (@Partition) q_iff

theorem negative_world :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {FO.Q.neg}) ↔ World (fun e => ¬ Partition e) :=
  world_iff FO.Q.neg (fun e => ¬ Partition e) (fun e => not_congr (q_iff e))

theorem supercompact_world :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {SC}) ↔ World (fun e => ∃ k, Supercompact e k) :=
  world_iff SC (fun e => ∃ k, Supercompact e k) sc_iff

end Erdos1167.Certificate.Internal
