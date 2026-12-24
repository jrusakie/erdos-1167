import Certificado.Densos
import Certificado.Acuerdo

/-!
Forcing theorem for the ground-bounded simple language, over the actual
generic quotient of a model of ZFC. Includes variable assignments. There
is no requirement that this model have standard ordinals or integers.
-/
open OAI.PartitionConsistency.ForcingQuotient
namespace Puente.Fragment
open Tables
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {G : GenericFilter P}

theorem finds_exists (hG : Gen M G) {I : Type} [Cod M I] {D : I → P → Prop}
    (d : Df M (fun z : I × P => D z.1 z.2)) (h : ∀ i, Down (D i)) :
    Finds G (Dense (fun p => ∃ i, D i p)) ↔ ∃ i, Finds G (D i) := by
  have he : Df M (fun p => ∃ i, D i p) :=
    Df.ex (p := fun p i => D i p) (d.comp (f := fun z : P × I => (z.2,z.1)) (by fun_prop))
  rw [finds_dense hG he (by rintro _ _ ⟨i,hi⟩ hq; exact ⟨i,h i hi hq⟩)]
  exact ⟨fun ⟨p,hp,i,hi⟩ => ⟨i,p,hp,hi⟩,fun ⟨i,p,hp,hi⟩ => ⟨p,hp,i,hi⟩⟩

theorem finds_all (hG : Gen M G) {I : Type} [Cod M I] {D : I → P → Prop}
    (d : Df M (fun z : I × P => D z.1 z.2)) (h : ∀ i, Down (D i)) (l : ∀ i, LocalTruth (D i)) :
    Finds G (fun p => ∀ i, D i p) ↔ ∀ i, Finds G (D i) := by
  have eq := finds_guard (A := fun (_ : I) (_ : P) => True) (B := D) hG
    (Df.const _) d (fun _ _ _ _ _ => trivial) h l
  obtain ⟨p,hp⟩ := Gm.ne G
  constructor
  · exact fun ⟨q,hq,ha⟩ i => ⟨q,hq,ha i⟩
  · intro hs
    obtain ⟨q,hq,hq'⟩ := eq.mpr fun i _ => hs i
    exact ⟨q,hq,fun i => hq' q le_rfl i trivial⟩

theorem finds_imp (hG : Gen M G) {A B : P → Prop}
    (da : Df M A) (db : Df M B) (ha : Down A) (hb : Down B) (lb : LocalTruth B) :
    Finds G (fun p => ∀ q ≤ p, A q → B q) ↔ (Finds G A → Finds G B) := by
  have eq := finds_guard (A := fun (_ : Prop) => A) (B := fun _ => B) hG
    (da.comp (f := fun z : Prop × P => z.2) (by fun_prop))
    (db.comp (f := fun z : Prop × P => z.2) (by fun_prop)) (fun _ => ha) (fun _ => hb) (fun _ => lb)
  constructor
  · rintro ⟨p,hp,h⟩
    exact eq.mp ⟨p,hp,fun q hq _ => h q hq⟩ True
  · intro h
    obtain ⟨p,hp,hp'⟩ := eq.mpr fun _ => h
    exact ⟨p,hp,fun q hq => hp' q hq True⟩

namespace Form
variable {A : Obj M} {n : ℕ} {Γ : Fin n → Arrow M}

theorem df_old (X : Obj M) (φ : Form M (A.prod X) Γ) (a : A.ty) (v : Fin n → M) :
    Df M (fun z : X.ty × P => raw φ (a,z.1) v z.2) :=
  φ.raw_df (g := fun z : X.ty × P => (a,z.1)) (v := fun _ => v) (f := fun z => z.2)
    (by fun_prop) (fun _ => Df.const _) (by fun_prop)

theorem df_new (B : Arrow M) (φ : Form M A (Fin.cons B Γ)) (a : A.ty) (v : Fin n → M) :
    Df M (fun z : M × P => raw φ a (Fin.cons z.1 v) z.2) :=
  φ.raw_df (g := fun _ => a) (v := fun z : M × P => Fin.cons z.1 v) (f := fun z => z.2)
    (Df.const _) (fun i => by
      refine Fin.cases ?_ (fun _ => ?_) i
      · exact Df.fst'
      · exact Df.const _) (by fun_prop)

variable [hG : Fact (Gen M G)]

omit hG in
theorem val_cons (v : Fin n → M) (τ : M) :
    vl G ∘ Fin.cons τ v = Fin.cons (vl G τ) (vl G ∘ v) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Raw forcing gives exactly truth in the extension. The only dense
sets used are definable over M. Universal function quantifiers use names
locally typed at q ≤ p. Existential witnesses may vary densely below p. -/
theorem truth (φ : Form M A Γ) : ∀ (a : A.ty) (v : Fin n → M),
    Finds G (raw φ a v) ↔ holds G φ a (vl G ∘ v) := by
  induction φ with
  | app i x s dx ds => exact fun _ _ => entry_truth.symm
  | chk t dt =>
    intro a v
    obtain ⟨p,hp⟩ := Gm.ne G
    exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨p,hp,h⟩⟩
  | and φ ψ ih ik =>
    intro a v
    exact (finds_and (A := raw φ a v) (B := raw ψ a v)
      φ.raw_mono ψ.raw_mono).trans (and_congr (ih a v) (ik a v))
  | or φ ψ ih ik =>
    intro a v
    have d := (raw_pred (P := P) φ a v).or (raw_pred ψ a v)
    have m : Down (fun p : P => raw φ a v p ∨ raw ψ a v p) :=
      fun h hq => h.imp (fun t => φ.raw_mono t hq) (fun t => ψ.raw_mono t hq)
    refine (finds_dense hG.out d m).trans (Iff.trans ?_ (or_congr (ih a v) (ik a v)))
    exact ⟨fun ⟨p,hp,h⟩ => h.imp (fun t => ⟨p,hp,t⟩) (fun t => ⟨p,hp,t⟩),
      fun h => h.elim (fun ⟨p,hp,t⟩ => ⟨p,hp,.inl t⟩) (fun ⟨p,hp,t⟩ => ⟨p,hp,.inr t⟩)⟩
  | imp φ ψ ih ik =>
    intro a v
    exact (finds_imp hG.out (φ.raw_pred a v) (ψ.raw_pred a v)
      φ.raw_mono ψ.raw_mono ψ.raw_dense).trans (imp_congr (ih a v) (ik a v))
  | all X φ ih =>
    intro a v
    exact (finds_all (D := fun i => raw φ (a,i) v) hG.out (df_old X φ a v)
      (fun _ => φ.raw_mono) (fun _ => φ.raw_dense)).trans (forall_congr' fun i => ih (a,i) v)
  | ex X φ ih =>
    intro a v
    exact (finds_exists (D := fun i => raw φ (a,i) v) hG.out (df_old X φ a v)
      (fun _ => φ.raw_mono)).trans (exists_congr fun i => ih (a,i) v)
  | allF B φ ih =>
    intro a v
    have e := finds_guard (A := fun τ p => Typed B.src.ty B.tgt.ty p τ)
      (B := fun τ p => raw φ a (Fin.cons τ v) p) hG.out (by fun_prop)
      (df_new B φ a v) (fun _ => Typed.mono) (fun _ => φ.raw_mono) (fun _ => φ.raw_dense)
    refine e.trans ?_
    constructor
    · intro h F
      obtain ⟨τ,he⟩ := vl_surj (cd F : Ext M G)
      have hm := map_of_new F
      rw [he] at hm
      have hh := (ih a (Fin.cons τ v)).mp (h τ (typed_truth.mp hm))
      rw [val_cons,← he] at hh
      exact hh
    · intro h τ hτ
      obtain ⟨F,he⟩ := new_of_map (typed_truth.mpr hτ)
      apply (ih a _).mpr
      rw [val_cons,he]
      exact h F
  | exF B φ ih =>
    intro a v
    have d := (show Df M (fun z : M × P => Typed B.src.ty B.tgt.ty z.2 z.1) by fun_prop).and
      (df_new B φ a v)
    have e := finds_exists (D := fun τ p => Typed B.src.ty B.tgt.ty p τ ∧
        raw φ a (Fin.cons τ v) p) hG.out d
      (fun _ _ _ h hq => ⟨h.1.mono hq,φ.raw_mono h.2 hq⟩)
    refine e.trans ?_
    constructor
    · rintro ⟨τ,p,hp,ht,hr⟩
      obtain ⟨F,he⟩ := new_of_map (ht.realize hp)
      have hh := (ih a _).mp ⟨p,hp,hr⟩
      rw [val_cons,he] at hh
      exact ⟨F,hh⟩
    · rintro ⟨F,hF⟩
      obtain ⟨τ,he⟩ := vl_surj (cd F : Ext M G)
      have hm := map_of_new F
      rw [he] at hm
      refine ⟨τ,(finds_and (A := fun p => Typed B.src.ty B.tgt.ty p τ)
        (B := raw φ a (Fin.cons τ v)) Typed.mono φ.raw_mono).mpr
        ⟨typed_truth.mp hm,(ih a _).mpr ?_⟩⟩
      rw [val_cons,← he]
      exact hF

/-- Truth for the coded table semantics of a closed sentence. -/
theorem simple_truth [Countable M] (φ : Form M A (n := 0) Fin.elim0) (a : A.ty) :
    Finds G (simple φ a (fun i => i.elim0)) ↔ holds G φ a Fin.elim0 := by
  have h := truth (G := G) φ a Fin.elim0
  rw [show (vl G ∘ Fin.elim0 : Fin 0 → Ext M G) = Fin.elim0 from Subsingleton.elim _ _] at h
  exact (exists_congr fun p => and_congr_right fun _ => φ.closed_agreement a p).trans h

end Form
end Puente.Fragment
