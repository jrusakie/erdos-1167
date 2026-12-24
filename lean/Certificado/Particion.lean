import Certificado.Coloraciones
import Certificado.Interna

/-!
Second reading of the target sentence. The function coding the targets
may be arbitrary in the model. In particular neither the colour set nor
the range of the target family is assumed finite or regular.
-/
namespace Puente.Reading
open StdTypes Erdos1167.FO.Controls Erdos1167.Certificate
noncomputable section

variable {M : Type} [SetModel M] {d I : M}
local notation "E" => (SetModel.E (M := M))

theorem two_iff : Two E I ↔ Nontrivial (El I) := by
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩,fun e => h (congrArg Subtype.val e)⟩⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,i.property,j,j.property,fun e => h (Subtype.ext e)⟩

theorem finite_le (n : ℕ) :
    Erdos1167.FO.Controls.Le E (numeral M n).val d ↔ Emb M (Fin n) (El d) := by
  have : Finite (El (numeral M n).val) := Finite.of_equiv _ (standardFin M n)
  rw [le]
  exact ⟨fun h => Emb.trans ⟨_,finite_map (standardFin M n),(standardFin M n).injective⟩ h,
    fun h => Emb.trans ⟨_,finite_map (standardFin M n).symm,(standardFin M n).symm.injective⟩ h⟩

theorem target_family {n : ℕ} (T : Fn M (El I) M) :
    (∀ i t, Edge E (cd T) i t → Erdos1167.FO.Controls.Le E (numeral M n).val t) ↔
      ∀ i, Emb M (Fin n) (El (T i)) := by
  constructor
  · exact fun h i => (finite_le n).mp (h _ _ ((at_graph T i _).mpr rfl))
  · intro h i t ht
    obtain ⟨a,_,rfl⟩ := (in_graph T i t).mp ht
    exact (finite_le n).mpr (h a)

theorem succ_iff {t r : M} : IsSucc E t r ↔ t = suc r :=
  ⟨fun h => set_ext fun _ => (h _).trans mem_suc.symm,fun h => h ▸ fun _ => mem_suc⟩

variable [StableOmega M]

def NSU (M : Type) [SetModel M] [StableOmega M] : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : M, Emb M (Om M) (El L) → ∀ I : M, Nontrivial (El I) →
    ∀ T : Fn M (El I) M, (∀ i, Emb M (Fin (n+1)) (El (T i))) →
      Part M (X := El (pow L)) (Le1 SetModel.E) (n+1) T →
      Part M (X := El L) (Erdos1167.FO.Controls.Le SetModel.E) n T

theorem partition_iff : Internal.Partition E ↔ NSU M := by
  constructor
  · intro h n hn L hL I hI T hT ha
    refine (arrow_iff _ T).mp ?_
    exact h (omega M) (omega_iff.mpr rfl) _ (numeral M n).property
      (numeral_two.mpr hn) _ (succ_iff.mpr rfl) L (le.mpr hL) I (two_iff.mpr hI)
      _ (funOn T) ((target_family T).mpr hT) (pow L) (pow_iff.mpr rfl) ((arrow_iff _ T).mpr ha)
  · intro h w hw r hr h2 t ht L hL I hI T hf hT P hP ha
    rw [omega_iff] at hw
    subst w
    have hu : Nontrivial (El I) := two_iff.mp hI
    obtain ⟨n,he⟩ := StableOmega.onto (⟨r,hr⟩ : Om M)
    have er : (numeral M n).val = r := congrArg Subtype.val he
    subst r
    rw [succ_iff] at ht
    subst t
    rw [pow_iff] at hP
    subst P
    obtain ⟨g,rfl⟩ := to_fn hf
    exact (arrow_iff _ g).mpr (h n (numeral_two.mp h2) L (le.mp hL) I hu g
      ((target_family (n := n+1) g).mp hT) ((arrow_iff _ g).mp ha))

/-- The actual closed sentence in a structure with standard omega. -/
theorem faithful :
    OAI.PartitionConsistency.Formula.Realize E Fin.elim0 Erdos1167.FO.Q ↔ NSU M :=
  (Internal.q_iff _).trans partition_iff

end
end Puente.Reading
