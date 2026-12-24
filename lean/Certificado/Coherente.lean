import Certificado.LimiteMedida

/-!
A coherent sequence of internal measures. The rank comparison at the
terminal ordinal is the left disjunct. All indices are active there.
-/
namespace Puente.Mag
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ r : Ic M}

structure Sequence (k χ : Ic M) where
  a : k.Inacc
  high : Ic.omega M < χ
  small : χ.exp < k
  o : Fn M (Point k) χ.V
  U : Fn M (Point k) (Family k χ)
  nm : ∀ x i, x = cap k ∨ i < o x → NM χ x (U x i)
  rank : ∀ x i, x = cap k ∨ i < o x → Likes (U x i) (fun y => o y = i)
  coh : ∀ x i, x = cap k ∨ i < o x → ∀ j, j < i → ∀ X : Sub k,
    (U x j X ↔ Likes (U x i) (fun y => U y j X))

theorem coherent_sequence (p : PartialSC k r) (le : k.exp ≤ r)
    (hi : Ic.omega M < χ) (l : χ.exp < k) : Nonempty (Sequence k χ) := by
  classical
  have a := p.inacc ((Ic.lt_exp _).le.trans le)
  obtain ⟨t⟩ := space p le
  obtain ⟨f,h⟩ := layers k hi.le
  obtain ⟨V,v⟩ := t.terminal a l h
  let U : Fn M (Point k) (Family k χ) := ⟨fun x => if x = cap k then V else (f x).2,by fun_prop⟩
  have key (x : Point k) (i : χ.V) (e : x = cap k ∨ i < (f x).1) :
      NM χ x (U x i) ∧ Level f i (U x) (U x i) := by
    by_cases q : x = cap k
    · subst x
      simpa only [U,ite_true] using v i
    simpa only [U,ite_eq_right q] using (h x).1 i (e.resolve_left q)
  refine ⟨⟨a,hi,l,⟨fun x => (f x).1,by fun_prop⟩,U,
    fun x i e => (key _ _ e).1,fun x i e => (key _ _ e).2.1,?_⟩⟩
  intro x i e j m X
  obtain ⟨n,_,b⟩ := key x i e
  refine (b j m X).trans (n.valid.agree (by fun_prop) (by fun_prop) n.lt ?_)
  intro y g
  simp only [U,ite_eq_right (g.trans_le (below x)).ne]

namespace Sequence
variable (c : Sequence k χ) {x b : Point k} {i j : χ.V}

def Active (x : Point k) (i : χ.V) := x = cap k ∨ i < c.o x
def Big (x : Point k) (p : Point k → Prop) := ∀ i, c.Active x i → Likes (c.U x i) p

@[fun_prop] theorem df_active {y : A → Point k} {m : A → χ.V} (d : Df M y) (e : Df M m) :
    Df M (fun a => c.Active (y a) (m a)) := by unfold Active; fun_prop

@[fun_prop] theorem df_big {y : A → Point k} {p : A → Point k → Prop}
    (d : Df M y) (e : Df M (fun z : A × Point k => p z.1 z.2)) :
    Df M (fun a => c.Big (y a) (p a)) := by unfold Big; fun_prop

theorem active_cap (i : χ.V) : c.Active (cap k) i := Or.inl rfl

theorem Active.lower {c : Sequence k χ} (h : c.Active x i) (l : j < i) : c.Active x j :=
  h.imp_right fun e => l.trans e

theorem Active.n {c : Sequence k χ} (h : c.Active x i) : NM χ x (c.U x i) := c.nm _ _ h

theorem Active.at_lt {c : Sequence k χ} (h : c.Active x i) (l : x < cap k) : i < c.o x :=
  Or.resolve_left h l.ne

theorem lt_big (x : Point k) : c.Big x (fun y => y < x) := fun _ h => h.n.lt

theorem tail_big (l : b < x) : c.Big x (fun y => b < y) := fun _ h => h.n.tail _ l

theorem rank_big (x : Point k) : c.Big x (fun y => c.Active x (c.o y)) :=
  fun i h => h.n.valid.mono (c.rank x i h) (by fun_prop) fun _ e => e.symm ▸ h

theorem diag_big {P : Point k → Point k → Prop}
    (d : Df M (fun z : Point k × Point k => P z.1 z.2))
    (h : ∀ b, b < x → c.Big x (P b)) : c.Big x (fun y => ∀ b, b < y → P b y) :=
  fun _ r => r.n.diag d (fun b l => h b l _ r)

end Sequence
end
end Puente.Mag
