import Certificado.Diferencias
import Certificado.Aumento

/-!
Counterexamples transported along internal embeddings. The arrow for
an internal cardinal has the same meaning on every internal carrier
of that size. Colour functions are total off the layer as well.
-/
namespace Puente
open StdTypes Set Dlt
noncomputable section
variable {M A B Γ Δ Z : Type} [SetModel M]
  [Cod M A] [Cod M B] [Cod M Γ] [Cod M Δ] [Cod M Z] [Small M A] [Small M B]

abbrev countIn (M : Type) [SetModel M] {A : Type} [Cod M A] [Small M A] (X : Set A) :=
  num M (fun x => x ∈ X)

omit [Small M A] [Small M B] in
theorem df_image {p : Set A} (dp : Df M (fun x => x ∈ p)) {f : A → B} (df : Df M f) :
    Df M (fun y => y ∈ f '' p) := by
  simp only [Set.mem_image]
  fun_prop

theorem count_image {p : Set A} (dp : Df M (fun x => x ∈ p)) {f : A → B} (df : Df M f)
    (hi : Set.InjOn f p) : countIn M (f '' p) = countIn M p :=
  le_antisymm (num_range dp (df_image dp df) df (fun _ h => h))
    (num_inj dp (df_image dp df) df (fun x h => ⟨x,h,rfl⟩) (fun _ h _ g => hi h g))

theorem count_mono {p q : Set A} (dp : Df M (fun x => x ∈ p)) (dq : Df M (fun x => x ∈ q))
    (h : p ⊆ q) : countIn M p ≤ countIn M q := num_mono dp dq (fun _ hx => h hx)

theorem enum_in (M : Type) [SetModel M] (A : Type) [Cod M A] [Small M A] :
    countIn M (univ : Set A) = Ic.mk M A := num_all

variable [StableOmega M]

@[fun_prop] theorem Df.fin_image [DecidableEq B] {s : Z → Finset A} {f : Z → A → B}
    (ds : Df M s) (df : Df M (fun z : Z × A => f z.1 z.2)) :
    Df M (fun z => (s z).image (f z)) := by
  rw [Df.finite_iff]
  simp only [Finset.mem_image]
  fun_prop

namespace Partition

def Bad {M A Γ : Type} [SetModel M] [StableOmega M] [Cod M A] [Small M A] [Cod M Γ]
    (k : Γ → Ic M) (r : ℕ) (f : Finset A → Γ) : Prop :=
  Df M f ∧ ∀ (i : Γ) (X : Set A), Df M (fun x => x ∈ X) → k i ≤ countIn M X →
    Hom r X (fun s => f s = i) → False

def Fails (l : Ic M) (r : ℕ) (k : Γ → Ic M) :=
  ∃ f : Finset l.V → Γ, Bad k r f

variable {l m : Ic M} {r : ℕ} {k k' : Γ → Ic M} {f : Finset A → Γ}

theorem Bad.pull [DecidableEq A] (hf : Bad k r f) {j : B → A} (dj : Df M j)
    (h : Function.Injective j) : Bad k r (fun s : Finset B => f (s.image j)) := by
  have df := hf.1
  refine ⟨by fun_prop,fun i X dx hx hs => hf.2 i (j '' X) (df_image dx dj)
    ((count_image dx dj h.injOn).symm ▸ hx) ?_⟩
  intro t ht htX
  obtain ⟨s,hsX,rfl⟩ := Finset.subset_set_image_iff.mp htX
  exact hs s ((Finset.card_image_of_injective s h).symm.trans ht) hsX

theorem Bad.on_smaller (hf : Bad k r f) (h : Ic.mk M B ≤ Ic.mk M A) :
    ∃ c : Finset B → Γ, Bad k r c := by
  classical
  obtain ⟨j,dj,hi⟩ := Ic.mk_le.mp h
  exact ⟨_,hf.pull dj hi⟩

theorem Bad.fails (hf : Bad k r f) (h : l ≤ Ic.mk M A) : Fails l r k :=
  hf.on_smaller ((Ic.mk_V _).trans_le h)

theorem Fails.on_type (h : Fails l r k) (hm : Ic.mk M A ≤ l) : ∃ f : Finset A → Γ, Bad k r f := by
  obtain ⟨_,hf⟩ := h
  exact hf.on_smaller (hm.trans_eq (Ic.mk_V _).symm)

theorem Fails.restrict (h : Fails l r k) (le : m ≤ l) : Fails m r k :=
  h.on_type ((Ic.mk_V _).trans_le le)

theorem Bad.mono (h : Bad k r f) (le : ∀ i, k i ≤ k' i) : Bad k' r f :=
  ⟨h.1,fun i _ dx hx => h.2 _ _ dx ((le i).trans hx)⟩

theorem Fails.mono (h : Fails l r k) (le : ∀ i, k i ≤ k' i) : Fails l r k' :=
  h.imp fun _ hf => hf.mono le

omit [StableOmega M] in
theorem sublayer {X : Set A} (dx : Df M (fun x => x ∈ X)) (hx : Ic.nat M r ≤ countIn M X) :
    ∃ s : Finset A, s.card = r ∧ ↑s ⊆ X := by
  obtain ⟨s,_,hsX,hs⟩ := exists_superset (t := ∅) (by simp) (Nat.zero_le r) ((nat_le_num dx).mp hx)
  exact ⟨_,hs,hsX⟩

theorem Bad.rename {t : Δ → Ic M} {j : Γ → Δ} (h : Bad k r f) (dj : Df M j)
    (inj : Function.Injective j) (le : ∀ a, k a ≤ t (j a)) (low : ∀ a, Ic.nat M r ≤ t a) :
    Bad t r (fun s => j (f s)) := by
  have df := h.1
  refine ⟨by fun_prop,fun i X dx hx hs => ?_⟩
  obtain ⟨s,e,g⟩ := sublayer dx ((low i).trans hx)
  have he := hs s e g
  subst i
  exact h.2 _ X dx ((le _).trans hx) fun u hu gu => inj (hs u hu gu)

theorem Fails.rename {t : Δ → Ic M} {j : Γ → Δ} (h : Fails l r k) (dj : Df M j)
    (inj : Function.Injective j) (le : ∀ a, k a ≤ t (j a)) (low : ∀ a, Ic.nat M r ≤ t a) :
    Fails l r t := by
  obtain ⟨_,hf⟩ := h
  exact ⟨_,hf.rename dj inj le low⟩

end Partition
end
end Puente
