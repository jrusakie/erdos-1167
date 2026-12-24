import Certificado.Definibilidad

/-!
Generic-filter operations used for conjunction, dense witnesses, and
guarded universal quantifiers. The guards allow names that are typed only
locally. Every set fed to the genericity predicate is proved definable.
-/
open OAI.PartitionConsistency.ForcingQuotient
namespace Puente.Fragment

variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {G : GenericFilter P}

def Finds (G : GenericFilter P) (D : P → Prop) : Prop := ∃ p, Gm G p ∧ D p

def Down (D : P → Prop) : Prop := ∀ {p q}, D p → q ≤ p → D q

def LocalTruth (D : P → Prop) : Prop := ∀ {p}, (∀ q ≤ p, ∃ r ≤ q, D r) → D p

def Dense (D : P → Prop) (p : P) : Prop := ∀ q ≤ p, ∃ r ≤ q, D r

omit [Cod M P] [Small M P] hP in
theorem finds_and {A B : P → Prop} (ha : Down A) (hb : Down B) :
    Finds G (fun p => A p ∧ B p) ↔ Finds G A ∧ Finds G B := by
  constructor
  · rintro ⟨p,hp,h,h'⟩
    exact ⟨⟨p,hp,h⟩,p,hp,h'⟩
  · rintro ⟨⟨p,hp,h⟩,q,hq,h'⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hp.dir hq
    exact ⟨r,hr,ha h hrp,hb h' hrq⟩

theorem finds_dense (hG : Gen M G) {D : P → Prop} (hd : Df M D) (hm : Down D) :
    Finds G (Dense D) ↔ Finds G D := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨r,hr,_,hD⟩ := hG.below hp hd h
    exact ⟨r,hr,hD⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,fun q hq => ⟨q,le_rfl,hm h hq⟩⟩

variable {I : Type} [Cod M I] {A B : I → P → Prop}

/-- At p, every extension satisfying the guard has the required property. -/
def Guard (A B : I → P → Prop) (p : P) : Prop :=
  ∀ q ≤ p, ∀ i, A i q → B i q

/-- If the universal assertion fails, there is a stronger condition
exhibiting a guard whose conclusion cannot become true. -/
def Failure (A B : I → P → Prop) (p : P) : Prop :=
  ∃ i, A i p ∧ ∀ q ≤ p, ¬ B i q

theorem finds_guard (hG : Gen M G) (da : Df M (fun z : I × P => A z.1 z.2))
    (db : Df M (fun z : I × P => B z.1 z.2)) (ha : ∀ i, Down (A i))
    (mb : ∀ i, Down (B i)) (hb : ∀ i, LocalTruth (B i)) :
    Finds G (Guard A B) ↔ ∀ i, Finds G (A i) → Finds G (B i) := by
  have daf {U : Type} [Cod M U] {x : U → I} {f : U → P}
      (hx : Df M x) (hf : Df M f) : Df M (fun u => A (x u) (f u)) :=
    da.comp (f := fun u => (x u,f u)) (by fun_prop)
  have dbf {U : Type} [Cod M U] {x : U → I} {f : U → P}
      (hx : Df M x) (hf : Df M f) : Df M (fun u => B (x u) (f u)) :=
    db.comp (f := fun u => (x u,f u)) (by fun_prop)
  have d : Df M (fun p => Guard A B p ∨ Failure A B p) := by
    unfold Guard Failure
    have d1 := daf (x := fun z : (P × P) × I => z.2) (f := fun z => z.1.2) (by fun_prop) (by fun_prop)
    have d2 := dbf (x := fun z : (P × P) × I => z.2) (f := fun z => z.1.2) (by fun_prop) (by fun_prop)
    have d3 := daf (x := fun z : P × I => z.2) (f := fun z => z.1) (by fun_prop) (by fun_prop)
    have d4 := dbf (x := fun z : (P × I) × P => z.1.2) (f := fun z => z.2) (by fun_prop) (by fun_prop)
    fun_prop
  constructor
  · rintro ⟨p,hp,h⟩ i ⟨q,hq,h'⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hp.dir hq
    exact ⟨r,hr,h r hrp i (ha i h' hrq)⟩
  · intro h
    have dense : ∀ p : P, ∃ q ≤ p, Guard A B q ∨ Failure A B q := by
      intro p
      by_cases good : Guard A B p
      · exact ⟨p,le_rfl,.inl good⟩
      unfold Guard at good
      push Not at good
      obtain ⟨q,hq,i,hA,hB⟩ := good
      have hh : ¬ ∀ r ≤ q, ∃ s ≤ r, B i s := fun t => hB (hb i t)
      push Not at hh
      obtain ⟨r,hr,hn⟩ := hh
      exact ⟨r,hr.trans hq,.inr ⟨i,ha i hA hr,hn⟩⟩
    obtain ⟨p,hp,hp'⟩ := hG.meet _ d dense
    rcases hp' with hyes|⟨i,hA,hB⟩
    · exact ⟨p,hp,hyes⟩
    obtain ⟨q,hq,hq'⟩ := h i ⟨p,hp,hA⟩
    obtain ⟨r,_,hrp,hrq⟩ := hp.dir hq
    exact False.elim (hB _ hrp (mb i hq' hrq))

end Puente.Fragment
