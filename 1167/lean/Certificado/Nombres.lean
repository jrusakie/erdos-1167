import FirstOrder.Tools

/-!
Ordinary set names and small tables.  This specializes the forcing language
of OAI.PartitionConsistency, not a semantics postulated for the purpose.
All sets of inputs and outputs use fixed ground codes.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176 Erdos1176.Force Erdos1176.Force.Fn Erdos1176.Force.Tk
open Function Set
namespace Erdos1167.Certificate.Names
open FO
universe u
variable {P X S : Type u} [PartialOrder P] [OrderTop P]
noncomputable section

local notation:50 x " ∈[" p "] " y:51 => ForcingQuotient.AtomicData.MemF (SymmetricSystem.atomic (sys _)) p x y
local notation:50 x " ≈[" p "] " y:51 => ForcingQuotient.AtomicData.EqF (SymmetricSystem.atomic (sys _)) p x y

def Maps (p : P) (f : (sys P).Name) (a : X → ZFSet.{u}) (b : S → ZFSet.{u}) : Prop :=
  (sys P).Forces ![f, chk (img a univ), chk (img b univ)] p (SetLanguage.mapsTo 0 1 2)

variable {a : X → ZFSet.{u}} {b : S → ZFSet.{u}} {p q : P} {f : (sys P).Name}

theorem Maps.mono (h : Maps p f a b) (hq : q ≤ p) : Maps q f a b :=
  (sys P).atomic.forceFormula_mono hq h

theorem mem_code (a : X → ZFSet.{u}) (x : X) (p : P) :
    chk (a x) ∈[p] chk (img a univ) :=
  memF_chk_iff.mpr (mem_img.mpr ⟨x, mem_univ x, rfl⟩)

theorem maps_graph (ha : Injective a) (b : S → ZFSet.{u}) (c : X → PName P S) (p : P) :
    Maps p (graph a b c) a b := by
  unfold Maps
  rw [forces_mapsTo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨(forces_functionOn_iff _ _ 0 1).mpr (funF_graph ha c p), ?_⟩
  intro x y q _ _ r _ he
  refine memF_of_dense fun s hs => ?_
  obtain ⟨t, ht, _, v, _, _, hy⟩ := app_graph.mp he s hs
  exact ⟨t, ht, (memF_congr_left hy).mpr (mem_code b v t)⟩

theorem Maps.decide (h : Maps p f a b) (x : X) (hq : q ≤ p) :
    ∃ r ≤ q, ∃ s, App r f (chk (a x)) (chk (b s)) := by
  obtain ⟨r, hr, y, hy, hed⟩ := mapsTo_total h hq (mem_code a x q) q le_rfl
  obtain ⟨t, ht, s, _, he⟩ := memF_img.mp hy r le_rfl
  exact ⟨t, ht.trans hr, s, (app_congr ((sys P).atomic.eq_refl _ _)
    ((sys P).atomic.eq_refl _ _) he).mp (app_mono ht hed)⟩

theorem Maps.unique (h : Maps p f a b) (hb : Injective b) (x : X) (hq : q ≤ p)
    {s t : S} (hs : App q f (chk (a x)) (chk (b s))) (ht : App q f (chk (a x)) (chk (b t))) :
    s = t := by
  apply hb
  apply chk_eq_of_eqF _ _ q
  refine eqF_of_dense fun r hr => ?_
  obtain ⟨v, hv, _, _, hu⟩ := functionOn_total ![f, chk (img a univ)] p 0 1
    (mapsTo_function h) _ hq (mem_code a x q) r hr
  exact ⟨v, hv, (sys P).atomic.eq_trans (hu _ v le_rfl (app_mono (hv.trans hr) hs))
    ((sys P).atomic.eq_symm (hu _ v le_rfl (app_mono (hv.trans hr) ht)))⟩

/-- On the cone of a locally typed name, the raw decisions are exactly
its application relation on checked inputs and outputs. No global section
of the codomain is assumed. The construction also covers both empty types. -/
theorem simultaneous (h : Maps p f a b) (hb : Injective b) :
    ∃ c : X → PName P S, ∀ x q, q ≤ p → ∀ s,
      (c x).forces q s ↔ App q f (chk (a x)) (chk (b s)) := by
  classical
  by_cases hx : Nonempty X
  · obtain ⟨_, _, d, _⟩ := h.decide (Classical.choice hx) le_rfl
    let D : X → P → S → Prop := fun x q s => q ≤ p ∧ App q f (chk (a x)) (chk (b s))
    obtain ⟨c, hc, _⟩ := exists_name_of_table p d D (fun _ _ _ hd => hd.1)
      (fun _ _ _ _ hr hd => ⟨hr.trans hd.1, app_mono hr hd.2⟩)
      (fun x _ _ _ hs ht => h.unique hb x hs.1 hs.2 ht.2) (fun x q hq => by
        obtain ⟨r, hr, s, hs⟩ := h.decide x hq
        exact ⟨r, hr, s, hr.trans hq, hs⟩)
    refine ⟨c, fun x q hq s => ?_⟩
    rw [hc]
    exact ⟨fun hed => hed.elim And.right (fun e => (e.1 ⟨q, le_rfl, hq⟩).elim),
      fun e => Or.inl ⟨hq, e⟩⟩
  · exact ⟨fun x => (hx ⟨x⟩).elim, fun x => (hx ⟨x⟩).elim⟩

/-- Any member of the arbitrary graph can densely be presented by a checked
ordered pair. This uses the no-junk conjunct of the object-language map. -/
theorem Maps.member (h : Maps p f a b) {z : (sys P).Name} (hq : q ≤ p) (hz : z ∈[q] f) :
    ∃ r ≤ q, ∃ x s, App r f (chk (a x)) (chk (b s)) ∧ z ≈[r] opair (chk (a x)) (chk (b s)) := by
  have hh : FunF p f (chk (img a univ)) := (forces_functionOn_iff _ _ 0 1).mp (mapsTo_function h)
  obtain ⟨r, hr, u, hu⟩ := hh.1 z q hq hz q le_rfl
  obtain ⟨t, ht, v, hum, hpair⟩ := hu r le_rfl
  have hv : App t f u v := (app_iff_mem_opair _ _ _ _).mpr
    ((memF_congr_left hpair).mp ((sys P).atomic.mem_mono (ht.trans hr) hz))
  have hvm := mapsTo_value h ((ht.trans hr).trans hq) hum hv
  obtain ⟨w, hw, x, _, he⟩ := memF_img.mp hum t le_rfl
  obtain ⟨y, hy, s, _, he'⟩ := memF_img.mp hvm w hw
  have he₁ := (sys P).atomic.eq_mono hy he
  exact ⟨y, (hy.trans hw).trans (ht.trans hr), x, s,
    (app_congr ((sys P).atomic.eq_refl _ _) he₁ he').mp (app_mono (hy.trans hw) hv),
    (sys P).atomic.eq_trans ((sys P).atomic.eq_mono (hy.trans hw) hpair) (eq_opair_congr he₁ he')⟩

/-- Ordinary names lemma. The family is chosen once, before quantifying
over stronger conditions. Equality is forced equality of names as sets. -/
theorem local_graph (h : Maps p f a b) (hb : Injective b) :
    ∃ c : X → PName P S, f ≈[p] graph a b c := by
  obtain ⟨c, hc⟩ := simultaneous h hb
  refine ⟨c, (sys P).eq_of_same_members ?_⟩
  intro z q hq
  rw [memF_graph]
  constructor
  · intro hz t ht
    obtain ⟨r, hr, x, s, he, hp⟩ := h.member (ht.trans hq) ((sys P).atomic.mem_mono ht hz)
    exact ⟨r, hr, x, s, (hc x r (hr.trans (ht.trans hq)) s).mpr he, hp⟩
  · intro hz
    refine memF_of_dense fun t ht => ?_
    obtain ⟨r, hr, x, s, hs, hp⟩ := hz t ht
    exact ⟨r, hr, (memF_congr_left hp).mpr ((app_iff_mem_opair _ _ _ _).mp
      ((hc x r (hr.trans (ht.trans hq)) s).mp hs))⟩

theorem applications (ha : Injective a) (hb : Injective b) {c : X → PName P S}
    (h : f ≈[p] graph a b c) (hq : q ≤ p) (x : X) (s : S) :
    App q f (chk (a x)) (chk (b s)) ↔ (c x).Val q s := by
  rw [app_congr ((sys P).atomic.eq_mono hq h) ((sys P).atomic.eq_refl _ _) ((sys P).atomic.eq_refl _ _)]
  exact app_graph_iff ha hb

end
end Erdos1167.Certificate.Names
