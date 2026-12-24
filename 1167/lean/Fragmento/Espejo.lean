import Fragmento.Cortes

/-! Łoś-style reflection with no ultrapower model. For each fixed
formula one gets a measure-one set. We do not form the intersection
over the standard formulas, which need not be an internal family. -/
namespace Puente.Bounded.Slice
open Filter Trace OAI.PartitionConsistency
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} (t : Sky k)

theorem all_pi {p : t.S → M → Prop} {q : M → Prop}
    (d : Df M (fun z : t.S × M => p z.1 z.2))
    (h : ∀ y, y ε t.Y → ∀ᶠ s in t.D, p s (pi s.val y) ↔ q y) :
    ∀ᶠ s in t.D, (∀ b, b ε pi s.val t.Y → p s b) ↔ ∀ y, y ε t.Y → q y := by
  by_cases e : ∀ y, y ε t.Y → q y
  · exact (t.each d (fun y hy => (h y hy).mono fun _ g => g.mpr (e y hy))).mono
      fun _ l => iff_of_true l e
  · obtain ⟨y,hy,ny⟩ := not_forall.mp e |>.imp fun _ h => not_imp.mp h
    filter_upwards [t.fine hy,h y hy] with s g r
    exact iff_of_false (fun l => ny (r.mp (l _ (into g hy)))) e

theorem ex_pi {p : t.S → M → Prop} {q : M → Prop}
    (d : Df M (fun z : t.S × M => p z.1 z.2))
    (h : ∀ y, y ε t.Y → ∀ᶠ s in t.D, p s (pi s.val y) ↔ q y) :
    ∀ᶠ s in t.D, (∃ b, b ε pi s.val t.Y ∧ p s b) ↔ ∃ y, y ε t.Y ∧ q y := by
  have a := all_pi t (q := fun y => ¬q y) (p := fun s b => ¬p s b) d.not
    fun y hy => (h y hy).mono fun _ e => not_congr e
  filter_upwards [a] with s g
  simpa only [not_forall,exists_prop,not_imp,not_not] using not_congr g

theorem partial_df {n : ℕ} (p : Formula (n+1)) (v : Fin n → M) :
    Df M (fun z : t.S × M => eval (fun x => x ε pi z.1.val t.Y)
      (Fin.snoc (pi z.1.val ∘ v) z.2) p) := by
  exact definable p (w := fun z : t.S × M => fun x => x ε pi z.1.val t.Y)
    (by fun_prop) (v := fun z => Fin.snoc (pi z.1.val ∘ v) z.2)
    (snoc_df (v := fun z : t.S × M => pi z.1.val ∘ v) (fun _ => by
      simp only [Function.comp_apply]; fun_prop) Df.snd')

theorem reflects {n : ℕ} (φ : Formula n) (v : Fin n → M) (h : ∀ i, v i ε t.Y) :
    ∀ᶠ s in t.D, eval (fun x => x ε pi s.val t.Y) (pi s.val ∘ v) φ ↔
      eval (fun x => x ε t.Y) v φ := by
  induction φ with
  | bot => exact Eventually.of_forall fun _ => Iff.rfl
  | mem i j => exact t.keeps (h i) (h j)
  | equal i j => exact Sky.equal (h i) (h j)
  | imp p q a b => exact imp_ae (a _ h) (b _ h)
  | conj p q a b => exact and_ae (a _ h) (b _ h)
  | disj p q a b => exact ((a _ h).and (b _ h)).mono fun _ l => or_congr l.1 l.2
  | all p ih =>
    simp only [eval]
    refine all_pi t (partial_df t p v) fun y hy => ?_
    have a := ih (Fin.snoc v y) (by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h,hy])
    simpa only [map_snoc] using a
  | ex p ih =>
    simp only [eval]
    refine ex_pi t (partial_df t p v) fun y hy => ?_
    have a := ih (Fin.snoc v y) (by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h,hy])
    simpa only [map_snoc] using a

end
end Puente.Bounded.Slice

