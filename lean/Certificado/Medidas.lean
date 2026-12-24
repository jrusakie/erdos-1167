import Certificado.Sentencia
import FirstOrder.Textbook

/-!
Comparison in the actual set universe. Transport of ultrafilters, completeness,
fineness, concentration, and diagonal intersections along arbitrary copies.
No statement about inner models is obtained by specializing this equivalence.
-/
open Set Filter Cardinal OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open Erdos1176.Sent
namespace Erdos1167.Certificate.Measure
open FO
universe u

noncomputable section

variable {A L : Type u} {X K U : ZFSet.{u}} (a : A ≃ X)

theorem im_all : im a univ = X := by
  apply ZFSet.ext
  intro y
  refine ⟨fun h => im_subset a _ h, fun hy => ?_⟩
  obtain ⟨x, hx⟩ := a.surjective ⟨y, hy⟩
  exact (mem_im a).mpr ⟨x, mem_univ _, congrArg Subtype.val hx⟩

/-- The measure as a set of subsets of X. -/
def encode (D : Ultrafilter A) : ZFSet.{u} :=
  im (powEquiv a) (D : Filter A).sets

theorem mem_encode {D : Ultrafilter A} {Y : ZFSet.{u}} :
    Y ∈ encode a D ↔ ∃ B ∈ D, im a B = Y :=
  mem_im (powEquiv a)

theorem encode_large {D : Ultrafilter A} {B : Set A} :
    im a B ∈ encode a D ↔ B ∈ D :=
  apply_mem_im (powEquiv a) (x := B)

theorem ultra_encode (D : Ultrafilter A) : Ultra X (encode a D) := by
  refine ⟨(mem_encode a).mpr ⟨univ, univ_mem, im_all a⟩, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨B, hB, rfl⟩ := (mem_encode a).mp hY
    obtain ⟨x, hx⟩ := Ultrafilter.nonempty_of_mem hB
    exact ⟨im_subset a B, _, (apply_mem_im a).mpr hx⟩
  · intro Y hY Z hYZ hZ
    obtain ⟨B, hB, rfl⟩ := (mem_encode a).mp hY
    obtain ⟨C, rfl⟩ := exists_im a hZ
    exact (encode_large a).mpr (mem_of_superset hB ((im_subset_im a).mp hYZ))
  · intro Y hY Z hZ
    obtain ⟨B, hB, rfl⟩ := (mem_encode a).mp hY
    obtain ⟨C, hC, rfl⟩ := (mem_encode a).mp hZ
    exact ⟨im a (B ∩ C), (encode_large a).mpr (inter_mem hB hC),
      (im_subset_im a).mpr inter_subset_left, (im_subset_im a).mpr inter_subset_right⟩
  · intro Y hY
    obtain ⟨B, rfl⟩ := exists_im a hY
    rcases D.mem_or_compl_mem B with hB | hB
    · exact Or.inl ((encode_large a).mpr hB)
    refine Or.inr ⟨im a Bᶜ, (encode_large a).mpr hB, ?_⟩
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := (mem_im a).mp hx
    exact hy ((apply_mem_im a).mp hx')

theorem ultra_decode (h : Ultra X U) : ∃ D : Ultrafilter A, encode a D = U := by
  classical
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  let F : Filter A := {
    sets := {s | im a s ∈ U}
    univ_sets := by simpa only [mem_ofPred_eq, im_all] using h0
    sets_of_superset := fun {s t} hs hst => h2 _ hs _ ((im_subset_im a).mpr hst) (im_subset a t)
    inter_sets := fun {s t} hs ht => by
      obtain ⟨B, hB, hBs, hBt⟩ := h3 (im a s) hs (im a t) ht
      obtain ⟨b, rfl⟩ := exists_im a (h1 B hB).1
      exact h2 _ hB _ ((im_subset_im a).mpr (subset_inter ((im_subset_im a).mp hBs)
        ((im_subset_im a).mp hBt))) (im_subset a (s ∩ t)) }
  have alt : ∀ s : Set A, sᶜ ∉ F ↔ s ∈ F := by
    intro s
    change im a sᶜ ∉ U ↔ im a s ∈ U
    constructor
    · intro hn
      rcases h4 _ (im_subset a s) with hs | ⟨Z,hZ,hzs⟩
      · exact hs
      apply False.elim
      apply hn
      obtain ⟨z,rfl⟩ := exists_im a (h1 Z hZ).1
      exact h2 _ hZ _ ((im_subset_im a).mpr fun x hx hx' =>
        hzs _ ((apply_mem_im a).mpr hx) ((apply_mem_im a).mpr hx')) (im_subset a _)
    · intro hs hc
      obtain ⟨B,hB,hBs,hBc⟩ := h3 _ hs _ hc
      obtain ⟨x,hx⟩ := (h1 B hB).2
      obtain ⟨y,hy,he⟩ := (mem_im a).mp (hBs hx)
      have := hBc hx
      rw [← he] at this
      exact (apply_mem_im a).mp this hy
  let D := Ultrafilter.ofComplNotMemIff F alt
  refine ⟨D, ZFSet.ext fun Y => ?_⟩
  rw [mem_encode]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact hs
  · intro hY
    obtain ⟨s, rfl⟩ := exists_im a (h1 Y hY).1
    exact ⟨s, hY, rfl⟩

theorem complete_iff (k : L ≃ K) (D : Ultrafilter A) :
    Complete K (encode a D) ↔ CardinalInterFilter (D : Filter A) #L := by
  constructor
  · intro h
    refine ⟨fun B hB hD => ?_⟩
    have hs : im (powEquiv a) B ⊆ encode a D := (im_subset_im _).mpr (fun s hs => hD s hs)
    have hlt : ¬ Nonempty (K ↪ im (powEquiv a) B) := fun he =>
      hB.not_ge ((R0_iff k (imEquiv (powEquiv a) B)).mp he)
    obtain ⟨Y,hY,hYB⟩ := h _ hs hlt
    obtain ⟨C,hC,rfl⟩ := (mem_encode a).mp hY
    exact mem_of_superset hC fun x hx s hs =>
      (im_subset_im a).mp (hYB _ ((apply_mem_im (powEquiv a)).mpr hs)) hx
  · intro h B hB hlt
    have hu : B ⊆ X.powerset := fun _ hY =>
      (im_subset (powEquiv a) (D : Filter A).sets) (hB hY)
    obtain ⟨T, rfl⟩ := exists_im (powEquiv a) hu
    have hT : #T < #L := lt_of_not_ge fun hl =>
      hlt ((R0_iff k (imEquiv (powEquiv a) T)).mpr hl)
    have hTD : ∀ t ∈ T, t ∈ (D : Filter A) := fun t ht =>
      (encode_large a).mp (hB ((apply_mem_im (powEquiv a)).mpr ht))
    refine ⟨im a (⋂₀ T), (encode_large a).mpr (h.cardinal_sInter_mem T hT hTD), ?_⟩
    intro Y hY
    obtain ⟨s, hs, rfl⟩ := (mem_im (powEquiv a)).mp hY
    exact (im_subset_im a).mpr (sInter_subset_of_mem hs)

theorem small_iff (k : L ≃ K) (D : Ultrafilter (Set A)) :
    SmallSets K (encode (powEquiv a) D) ↔
      ∀ᶠ (x : Set A) in (D : Filter (Set A)), #x < #L := by
  constructor
  · rintro ⟨B,hB,hx⟩
    obtain ⟨C,hC,rfl⟩ := (mem_encode (powEquiv a)).mp hB
    exact mem_of_superset hC fun x h =>
      lt_of_not_ge fun hle => hx _ ((apply_mem_im (powEquiv a)).mpr h) ((R0_iff k (imEquiv a x)).mpr hle)
  · intro h
    refine ⟨im (powEquiv a) {x : Set A | #x < #L}, (encode_large _).mpr h, ?_⟩
    intro y hy he
    obtain ⟨x, hx, rfl⟩ := (mem_im (powEquiv a)).mp hy
    exact (show #x < #L from hx).not_ge ((R0_iff k (imEquiv a x)).mp he)

theorem fine_iff (D : Ultrafilter (Set A)) :
    Fine X (encode (powEquiv a) D) ↔ ∀ i : A, ∀ᶠ x in (D : Filter (Set A)), i ∈ x := by
  constructor
  · intro h i
    obtain ⟨B,hB,hx⟩ := h _ (a i).2
    obtain ⟨C,hC,rfl⟩ := (mem_encode (powEquiv a)).mp hB
    exact mem_of_superset hC fun x h => (apply_mem_im a).mp (hx _ ((apply_mem_im (powEquiv a)).mpr h))
  · intro h i hi
    obtain ⟨j,hj⟩ := a.surjective ⟨i,hi⟩
    refine ⟨im (powEquiv a) {x : Set A | j ∈ x}, (encode_large _).mpr (h j), ?_⟩
    intro x hx
    obtain ⟨s,hs,rfl⟩ := (mem_im (powEquiv a)).mp hx
    have hjs := (apply_mem_im a).mpr (show j ∈ s from hs)
    rw [hj] at hjs
    exact hjs

theorem normal_iff (D : Ultrafilter (Set A)) :
    Normal X (encode (powEquiv a) D) ↔
    ∀ B : A → Set (Set A), (∀ i, B i ∈ D) →
      ∀ᶠ x in (D : Filter (Set A)), ∀ i ∈ x, x ∈ B i := by
  constructor
  · intro h B hB
    let g : X → encode (powEquiv a) D :=
      fun x => ⟨im (powEquiv a) (B (a.symm x)), (encode_large _).mpr (hB _)⟩
    obtain ⟨Y,hY,hd⟩ := h (gr g) (isFunc_gr g)
    obtain ⟨C,hC,rfl⟩ := (mem_encode (powEquiv a)).mp hY
    refine mem_of_superset hC fun x hx i hi => ?_
    have he : ZFSet.pair (a i).1 (im (powEquiv a) (B i)) ∈ gr g := by
      rw [pair_mem_gr]
      refine ⟨(a i).2, ?_⟩
      change im (powEquiv a) (B (a.symm (a i))) = _
      rw [a.symm_apply_apply]
    exact (apply_mem_im (powEquiv a)).mp
      (hd _ ((apply_mem_im (powEquiv a)).mpr hx) _ ((apply_mem_im a).mpr hi) _ he)
  · intro h f hf
    obtain ⟨g,hg⟩ := exists_fun hf
    choose B hB hb using fun i : A => (mem_encode (powEquiv a)).mp (g (a i)).2
    refine ⟨im (powEquiv a) {x : Set A | ∀ i ∈ x, x ∈ B i}, (encode_large _).mpr (h B hB), ?_⟩
    intro x hx j hj Y hY
    obtain ⟨s,hs,rfl⟩ := (mem_im (powEquiv a)).mp hx
    obtain ⟨i,hi,rfl⟩ := (mem_im a).mp hj
    obtain ⟨_,rfl⟩ := (hg _ _).mp hY
    change im a s ∈ (g (a i)).1
    rw [← hb i]
    exact (apply_mem_im (powEquiv a)).mpr (hs i hi)

include a in
theorem onSet_iff (k : L ≃ K) :
    (∃ U, OnSet K X U) ↔ Textbook.NormalFine L A := by
  constructor
  · rintro ⟨U,hu,hc,hs,hf,hn⟩
    obtain ⟨D,rfl⟩ := ultra_decode (powEquiv a) hu
    exact ⟨D,(complete_iff (powEquiv a) k D).mp hc,(small_iff a k D).mp hs,
      (fine_iff a D).mp hf,(normal_iff a D).mp hn⟩
  · rintro ⟨D,hc,hs,hf,hn⟩
    exact ⟨_,ultra_encode (powEquiv a) D,(complete_iff (powEquiv a) k D).mpr hc,
      (small_iff a k D).mpr hs,(fine_iff a D).mpr hf,(normal_iff a D).mpr hn⟩

theorem uncountable_iff (k : L ≃ K) : (¬ Nonempty (K ↪ om.{u})) ↔ ℵ₀ < #L := by
  obtain ⟨e⟩ : Nonempty (ULift.{u} ℕ ≃ om.{u}) :=
    lift_mk_eq'.mp (by rw [om, mk_toZFSet, Ordinal.card_omega0]; simp)
  rw [← R0, R0_iff k e]
  simp

/-- Fidelity of SC in the ambient set universe, for all small X. -/
theorem faithful_SC : Realize ZFUniverse.E.{u} Fin.elim0 SC ↔
    ∃ L : Type u, ℵ₀ < #L ∧ ∀ X : Type u, Textbook.NormalFine L X := by
  rw [read_SC]
  constructor
  · rintro ⟨K,hK,h⟩
    obtain ⟨L,⟨k⟩⟩ := exists_type K
    refine ⟨L,(uncountable_iff k).mp hK,fun A => ?_⟩
    obtain ⟨X,⟨e⟩⟩ := exists_set A
    exact (onSet_iff e k).mp (h X)
  · rintro ⟨L,hL,h⟩
    obtain ⟨K,⟨k⟩⟩ := exists_set L
    refine ⟨K,(uncountable_iff k).mpr hL,fun X => ?_⟩
    obtain ⟨A,⟨e⟩⟩ := exists_type X
    exact (onSet_iff e k).mpr (h A)
end
end Erdos1167.Certificate.Measure
