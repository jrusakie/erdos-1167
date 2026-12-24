import Certificado.Compilacion

/-!
Comparison at every condition, not just at generics. This uses
countability precisely to obtain a generic through any condition.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open OAI.PartitionConsistency.ForcingQuotient
namespace Puente.Fragment
noncomputable section

variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {A : Obj M} {n : ℕ} {Γ : Fin n → Arrow M}

theorem from_generics [Countable M] {D E : P → Prop} (d : Down D) (e : Down E)
    (l : LocalTruth E) (h : ∀ G : GenericFilter P, Gen M G → Finds G D → Finds G E)
    {p : P} (hp : D p) : E p := by
  refine l fun q hq => ?_
  obtain ⟨G,hg,hG⟩ := exists_gen M q
  obtain ⟨s,hs,he⟩ := h G hG ⟨q,hg,d hp hq⟩
  obtain ⟨r,_,hr,hrs⟩ := hg.dir hs
  exact ⟨r,hr,e he hrs⟩

namespace Form

variable (P) in
def names (φ : Form M A Γ) (a : A.ty) (v : Fin n → M) : Fin (compile P φ).k → M :=
  Code.fill id (Fin.cons (ck M P a) v) (compile P φ).slot

theorem realize_compile (G : GenericFilter P) [Fact (Gen M G)] (φ : Form M A Γ)
    (a : A.ty) (v : Fin n → M) :
    Realize (EN G) (vl G ∘ names P φ a v) (compile P φ).body ↔ holds G φ a (vl G ∘ v) := by
  have he : vl G ∘ names P φ a v =
      Code.fill (vl G) (Fin.cons (vl G (ck M P a)) (vl G ∘ v)) (compile P φ).slot := by
    funext i
    simp only [names, Function.comp_apply, Code.fill, ← val_cons]
    cases (compile P φ).slot i <;> rfl
  rw [he]
  exact eval_compile φ a _

theorem finds_compile (G : GenericFilter P) (hG : Gen M G)
    (φ : Form M A Γ) (a : A.ty) (v : Fin n → M) :
    Finds G (raw φ a v) ↔ Finds G (fun p => Fo (names P φ a v) p (compile P φ).body) := by
  have : Fact (Gen M G) := ⟨hG⟩
  exact (truth φ a v).trans ((realize_compile G φ a v).symm.trans (tr hG _ _))

theorem ordinary [Countable M] (φ : Form M A Γ) (a : A.ty) (v : Fin n → M) (p : P) :
    raw φ a v p ↔ Fo (names P φ a v) p (compile P φ).body := by
  have d : Down (fun q => Fo (names P φ a v) q (compile P φ).body) :=
    fun h hr => (atom M P).force_mono _ _ hr h
  exact ⟨from_generics φ.raw_mono d (force_dense _) (fun G hg => (finds_compile G hg φ a v).mp),
    from_generics d φ.raw_mono φ.raw_dense (fun G hg => (finds_compile G hg φ a v).mpr)⟩

/-- All input slots may be represented by locally typed names. -/
theorem simple_ordinary [Countable M] (φ : Form M A Γ) (a : A.ty)
    {c : Env M P Γ} {v : Fin n → M} {p : P} (h : Match p c v) :
    simple φ a c p ↔ Fo (names P φ a v) p (compile P φ).body :=
  (φ.agreement a h).trans (φ.ordinary a v p)

/-- No matching assumptions or generic filter parameters for closed syntax. -/
theorem closed_ordinary [Countable M] (φ : Form M A (n := 0) Fin.elim0) (a : A.ty) (p : P) :
    simple φ a (fun i => i.elim0) p ↔ Fo (names P φ a Fin.elim0) p (compile P φ).body :=
  (φ.closed_agreement a p).trans (φ.ordinary a Fin.elim0 p)

end Form
end
end Puente.Fragment
