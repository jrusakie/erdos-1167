import Certificado.Cantidades

/-!
The four club properties used by the walks in the positive argument.
At a successor we use only the last point. There is no lower bound on
the cofinality of a point in the coherence clause.
-/
namespace Puente.Walk
noncomputable section
variable {M X : Type} [SetModel M] [Cod M X] [Small M X] [LinearOrder X] [IWO M X]
variable {k : Ic M} {γ : Type} [Cod M γ]

def Acc (p : X → Prop) (t : X) : Prop :=
  (∃ x, x < t) ∧ ∀ x, x < t → ∃ y, p y ∧ x < y ∧ y < t

def Limit (t : X) : Prop := Acc (fun _ => True) t

@[fun_prop] theorem df_acc {p : γ → X → Prop} {t : γ → X}
    (dp : Df M (fun z : γ × X => p z.1 z.2)) (dt : Df M t) :
    Df M (fun c => Acc (p c) (t c)) := by unfold Acc; fun_prop

@[fun_prop] theorem df_limit {t : γ → X} (dt : Df M t) : Df M (fun c => Limit (t c)) := by
  unfold Limit; fun_prop

theorem Acc.limit {p : X → Prop} {t : X} (h : Acc p t) : Limit t :=
  ⟨h.1,fun _ hx => (h.2 _ hx).imp fun _ hy => ⟨trivial,hy.2⟩⟩

structure AtLimits (k : Ic M) (C : X → X → Prop) : Prop where
  df : Df M (fun z : X × X => C z.1 z.2)
  sub : ∀ t, Limit t → ∀ y, C t y → y < t
  cof : ∀ t, Limit t → ∀ x, x < t → ∃ y, C t y ∧ x < y
  short : ∀ t, Limit t → ∀ x, x < t → num M (fun y => C t y ∧ y < x) < k
  closed : ∀ t, Limit t → ∀ a, a < t → Acc (C t) a → C t a
  trace : ∀ t, Limit t → ∀ a, a < t → Acc (C t) a → ∀ y, C a y ↔ C t y ∧ y < a

structure Rows (k : Ic M) (D : X → X → Prop) : Prop where
  df : Df M (fun z : X × X => D z.1 z.2)
  sub : ∀ t y, D t y → y < t
  cof : ∀ t x, x < t → ∃ y, D t y ∧ x ≤ y
  short : ∀ t x, x < t → num M (fun y => D t y ∧ y < x) < k
  closed : ∀ t a, a < t → Acc (D t) a → D t a
  trace : ∀ t a, a < t → Acc (D t) a → ∀ y, D a y ↔ D t y ∧ y < a

def Square (k : Ic M) : Prop := ∃ D : k.succ.V → k.succ.V → Prop, Rows k D

def complete (C : X → X → Prop) (t y : X) : Prop :=
  (Limit t ∧ C t y) ∨ (¬ Limit t ∧ y < t ∧ ∀ z, z < t → z ≤ y)

variable {C : X → X → Prop}

theorem complete_at {t : X} (h : Limit t) : complete C t = C t := by
  ext
  simp [complete,h]

theorem complete_acc {t a : X} (l : a < t) (h : Acc (complete C t) a) : Limit t := by
  by_contra ht
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,hy,_,hya⟩ := h.2 _ hx
  exact not_lt_of_ge ((hy.resolve_left (fun h => ht h.1)).2.2 _ l) hya

theorem AtLimits.rows (h : AtLimits k C) (hi : Ic.omega M ≤ k) : Rows k (complete C) := by
  have hd := h.df
  refine ⟨?_,fun t y hy => ?_,fun t x hx => ?_,fun t x hx => ?_,fun t a l ha => ?_,fun t a l ha => ?_⟩
  · unfold complete
    fun_prop
  · exact hy.elim (fun ht => h.sub _ ht.1 _ ht.2) (fun ht => ht.2.1)
  · by_cases ht : Limit t
    · rw [complete_at ht]
      exact (h.cof t ht x hx).imp fun _ e => ⟨e.1,e.2.le⟩
    · have e : ∃ y, y < t ∧ ∀ z, z < t → z ≤ y := by
        by_contra! h'
        exact ht ⟨⟨x,hx⟩,fun y hy => by
          obtain ⟨z,hz,g⟩ := h' y hy
          exact ⟨z,trivial,g,hz⟩⟩
      obtain ⟨y,hy,g⟩ := e
      exact ⟨y,.inr ⟨ht,hy,g⟩,g x hx⟩
  · by_cases ht : Limit t
    · rw [complete_at ht]
      exact h.short _ ht _ hx
    · exact Ic.omega_pos hi fun y hy =>
        not_lt_of_ge ((hy.1.resolve_left (fun h => ht h.1)).2.2 _ hx) hy.2
  · have ht := complete_acc l ha
    rw [complete_at ht] at ha ⊢
    exact h.closed t ht a l ha
  · have ht := complete_acc l ha
    rw [complete_at ht] at ha ⊢
    rw [complete_at ha.limit]
    exact h.trace t ht a l ha

end
end Puente.Walk
