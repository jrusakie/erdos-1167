import Certificado.Fragmento

/-! Local comparison for every open formula. No generic filter is an
assumption of the comparison. Countability supplies test generics for the
two representation lemmas, including names typed only on a cone. -/

namespace Puente.Fragment
open Tables
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {A : Obj M} {n : ℕ} {Γ : Fin n → Arrow M}

def Match (p : P) (c : Env M P Γ) (v : Fin n → M) : Prop :=
  ∀ i, Corresponds p (c i) (v i)

omit hP in
theorem Match.mono {p q : P} {c : Env M P Γ} {v : Fin n → M} (h : Match p c v)
    (hq : q ≤ p) : Match q c v := fun i r hr => h i r (hr.trans hq)

omit hP in
theorem Match.cons {p : P} {c : Env M P Γ} {v : Fin n → M} (h : Match p c v)
    {B : Arrow M} {b : Rows M P B} {τ : M} (hb : Corresponds p b τ) :
    Match (Γ := Fin.cons B Γ) p (next (B := B) b c) (Fin.cons τ v) := by
  intro i
  exact Fin.cases hb h i

namespace Form

omit [Small M P] hP in
theorem simple_mono (φ : Form M A Γ) : ∀ {a : A.ty} {c : Env M P Γ} {p q : P},
    simple φ a c p → q ≤ p → simple φ a c q := by
  induction φ with
  | app => exact fun h hq => Erdos1167.PName.Val.mono h hq
  | chk => exact fun h _ => h
  | and φ ψ ih ik => exact fun h hq => ⟨ih h.1 hq,ik h.2 hq⟩
  | or | imp | ex | exF => exact fun h hq r hr => h r (hr.trans hq)
  | all X φ ih | allF X φ ih => exact fun h hq i => ih (h i) hq

theorem agreement [Countable M] (φ : Form M A Γ) : ∀ (a : A.ty) {c : Env M P Γ}
    {v : Fin n → M} {p : P}, Match p c v → (simple φ a c p ↔ raw φ a v p) := by
  induction φ with
  | app i x s _ _ => exact fun a {_ _ p} h => h i p le_rfl (x a) (s a)
  | chk => intro a c v p h; exact Iff.rfl
  | and φ ψ ih ik =>
    intro a c v p h
    exact and_congr (ih a h) (ik a h)
  | or φ ψ ih ik =>
    intro a c v p h
    simp only [simple,raw]
    exact forall₂_congr fun _ hq => exists_congr fun _ => and_congr_right fun hr =>
      or_congr (ih a (h.mono (hr.trans hq))) (ik a (h.mono (hr.trans hq)))
  | imp φ ψ ih ik =>
    intro a c v p h
    simp only [simple,raw]
    exact forall₂_congr fun _ hq => imp_congr (ih a (h.mono hq)) (ik a (h.mono hq))
  | all X φ ih =>
    intro a c v p h
    simp only [simple,raw]
    exact forall_congr' fun i => ih (a,i) h
  | ex X φ ih =>
    intro a c v p h
    simp only [simple,raw]
    exact forall₂_congr fun _ hq => exists_congr fun _ => and_congr_right fun hr =>
      exists_congr fun i => ih (a,i) (h.mono (hr.trans hq))
  | allF B φ ih =>
    intro a c v p h
    constructor
    · intro hs q hq τ hτ
      obtain ⟨b,hb⟩ := cover hτ
      exact (ih a ((h.mono hq).cons (B := B) hb)).mp (φ.simple_mono (hs b) hq)
    · intro hr b
      exact (ih a (h.cons (B := B) (present b p))).mpr (hr p le_rfl b.graph (b.graph_typed p))
  | exF B φ ih =>
    intro a c v p h
    constructor
    · intro hs q hq
      obtain ⟨r,hr,b,hb⟩ := hs q hq
      exact ⟨r,hr,b.graph,b.graph_typed r,
        (ih a ((h.mono (hr.trans hq)).cons (B := B) (present b r))).mp hb⟩
    · intro hu q hq
      obtain ⟨r,hr,τ,hτ,hh⟩ := hu q hq
      obtain ⟨b,hb⟩ := cover hτ
      exact ⟨r,hr,b,(ih a ((h.mono (hr.trans hq)).cons (B := B) hb)).mpr hh⟩

theorem closed_agreement [Countable M] (φ : Form M A (n := 0) Fin.elim0) (a : A.ty) (p : P) :
    simple φ a (fun i => i.elim0) p ↔ raw φ a Fin.elim0 p :=
  φ.agreement a fun i => i.elim0

end Form
end Puente.Fragment
