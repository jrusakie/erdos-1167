import Certificado.Naturales

/-!
For standard omega the finite subsets exactly coincide with the old
Finset type. The code used here is the graph of the characteristic
function. This is an encoding of subsets, not the set of members itself.
-/
namespace Puente
noncomputable section

variable {M α β γ : Type} [SetModel M] [Cod M α] [Cod M β] [Cod M γ]

abbrev via (M : Type) [SetModel M] {A B : Type} [Cod M B] (f : A → B)
    (h : Function.Bijective f) : Cod M A where
  code a := cd (f a)
  inj _ _ e := h.1 (cd_inj.mp e)
  dom' := (Dom.def (M := M) (α := B)).congr fun v => by
    constructor
    · exact fun ⟨a,e⟩ => ⟨f a,e⟩
    · rintro ⟨b,e⟩
      obtain ⟨a,rfl⟩ := h.2 b
      exact ⟨a,e⟩

namespace StdTypes

scoped instance cFin (n : ℕ) : Cod M (Fin n) :=
  via M (standardFin M n) (standardFin M n).bijective

scoped instance sFin (n : ℕ) : Small M (Fin n) :=
  Small.of_mem (numeral M n).val fun i => (standardFin M n i).property

variable [StableOmega M]

scoped instance cNat : Cod M ℕ := via M (numeral M) ⟨(numeral_mono M).injective,StableOmega.onto⟩
scoped instance sNat : Small M ℕ := Small.of_mem (omega M) fun n => (numeral M n).property

@[fun_prop] theorem df_numeral {f : α → ℕ} (h : Df M f) : Df M (fun x => numeral M (f x)) := h

scoped instance woNat : IWO M ℕ where
  le' := by
    have d : Df M (fun z : ℕ × ℕ => numeral M z.1 ≤ numeral M z.2) := by fun_prop
    exact d.congrP (fun _ => (numeral_mono M).le_iff_le.symm)
  min := by
    classical
    intro p _ h
    exact ⟨Nat.find h,Nat.find_spec h,fun _ ha => Nat.find_min' h ha⟩

end StdTypes

open StdTypes

variable [Small M α]

def indicator (M : Type) [SetModel M] {α : Type} [Cod M α] (s : Finset α) : Fn M α Prop :=
  ⟨fun a => a ∈ s,finite_df s.finite_toSet⟩

def listed (M : Type) [SetModel M] {α : Type} [Cod M α] (s : Fn M α Prop) : Prop :=
  (∀ a, ¬ s a) ∨ Fnt M s.toFun

theorem df_listed : Df M (listed M (α := α)) := by
  change Df M (fun s : Fn M α Prop => (∀ a, ¬ s a) ∨ Fnt M (fun a => s a))
  fun_prop

omit [Small M α] in
theorem indicator_listed (s : Finset α) : listed M (indicator M s) := by
  rcases isEmpty_or_nonempty α with e|ne
  · exact .inl fun a => (e.false a).elim
  · exact .inr (Fnt.of_finite s.finite_toSet)

variable [StableOmega M]

omit [Small M α] in
theorem listed_range {F : Fn M α Prop} (h : listed M F) :
    ∃ s : Finset α, F = indicator M s := by
  have he : {a | F a}.Finite := by
    rcases h with h | h
    · exact Set.finite_empty.subset fun a ha => (h a ha).elim
    · exact h.external
  exact ⟨he.toFinset,Fn.ext' fun a => propext (he.mem_toFinset.symm)⟩

namespace StdTypes
scoped instance cSet : Cod M (Finset α) where
  code s := cd (indicator M s)
  inj a b h := Finset.ext fun x => iff_of_eq (congrFun
    (congrArg Fn.toFun (cd_inj.mp h)) x)
  dom' := (df_listed (M := M) (α := α)).tr.congr fun v => by
    constructor
    · exact fun ⟨s,e⟩ => ⟨indicator M s,e,indicator_listed s⟩
    · rintro ⟨F,e,h⟩
      obtain ⟨s,rfl⟩ := listed_range h
      exact ⟨s,e⟩

scoped instance sSet : Small M (Finset α) :=
  Small.of_mem (all M (Fn M α Prop)) fun s => mem_all (indicator M s)

end StdTypes

@[fun_prop] theorem Df.indicator {s : γ → Finset α} (hs : Df M s) :
    Df M (fun z => Puente.indicator M (s z)) := hs

@[fun_prop] theorem Df.fin_mem {x : γ → α} {s : γ → Finset α} (hx : Df M x) (hs : Df M s) :
    Df M (fun z => x z ∈ s z) := hs.indicator.app hx

theorem Df.finite_iff {s : γ → Finset α} :
    Df M s ↔ Df M (fun z : γ × α => z.2 ∈ s z.1) := by
  refine ⟨fun hs => by fun_prop,fun h => ?_⟩
  exact Df.lam (h := fun a b => b ∈ s a) h (fun a => finite_df (s a).finite_toSet)

@[fun_prop] theorem Df.fin_sub {s t : γ → Finset α} (hs : Df M s) (ht : Df M t) :
    Df M (fun z => s z ⊆ t z) := by
  have h : Df M (fun z => ∀ x, x ∈ s z → x ∈ t z) := by fun_prop
  exact h.congrP fun _ => ⟨fun hh _ h => hh h,fun hh _ h => hh _ h⟩

@[fun_prop] theorem Df.fin_insert [DecidableEq α] {x : γ → α} {s : γ → Finset α}
    (hx : Df M x) (hs : Df M s) : Df M (fun z => insert (x z) (s z)) := by
  rw [Df.finite_iff]
  simp only [Finset.mem_insert]
  fun_prop

@[fun_prop] theorem Df.fin_single {x : γ → α} (hx : Df M x) :
    Df M (fun z => ({x z} : Finset α)) := by
  rw [Df.finite_iff]
  simp only [Finset.mem_singleton]
  fun_prop

end
end Puente
