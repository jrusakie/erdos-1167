import Certificado.PaletasTipicas

/-! Three consecutive choices. The second input is supplied after
the first system of limits, and the third input after the second. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W B C D : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  [Cod M B] [Small M B] [Cod M C] [Small M C] [Cod M D] [Small M D]
  {k : Ic M}

structure Scheme (k : Ic M) (W : Type) [Cod M W] [Small M W] [LinearOrder W] where
  a : k.Inacc
  v : Supports k (W × k.V)
  P : ℕ → Window k W → Prop
  first : ∀ (B : Type) [Cod M B] [Small M B], ∀ F : Family k W B, Narrow F →
    ∃ p, P 2 p ∧ p.Starts ∧ p.Captures F
  next : ∀ n p, P (n+1) p → ∀ (B : Type) [Cod M B] [Small M B], ∀ F : Family k W B,
    Narrow F → ∃ q, P n q ∧ p.Next q ∧ q.Captures F

theorem Three.scheme (h : Three k W) (a : k.Inacc) (u : PartialSC k k.exp)
    (w : Ic.mk M W ≤ k.exp) : Nonempty (Scheme k W) := by
  obtain ⟨P,j,e⟩ := h
  exact ⟨⟨a,u.2 _ (Ic.pair_le (a.inf.trans (Ic.lt_exp _).le) w
    ((Ic.mk_V k).trans_le (Ic.lt_exp k).le)),P,j,e⟩⟩

def A0 (H : Family k W B) (L : Limits k W B) := Extend (Blank k W) (take3 H) L
def A1 (H : Family k W B) (L : Limits k W B) (K : Limits k W C) (T : Limits k W (C × C × B)) :=
  Extend (A0 H L) (take2 L K) T

structure First (m : Scheme k W) (H : Family k W B) where
  p : Window k W
  key : m.P 2 p
  cap : p.Captures H
  hn : Narrow H
  L : Limits k W B
  rep : ∀ y z i, ∃ w, H (![z,w,y],i) = L (y,z,i)
  ready : p.Ready (A0 H L)

variable {m : Scheme k W} {H : Family k W B}

structure Second (b : First m H) (K : Limits k W C) where
  p : Window k W
  key : m.P 1 p
  sub : ∀ y, p.R y → b.p.Y y
  cap : p.Captures (times H (pairData b.L K))
  hn : Narrow (times H (pairData b.L K))
  T : Limits k W (C × C × B)
  rep : ∀ y z i, ∃ w, (K (y,w,i),K (w,y,i),b.L (y,w,i)) = T (y,z,i)
  ready : p.Ready (A1 H b.L K T)

variable {b : First m H} {K : Limits k W C}

structure Third (c : Second b K) (U : Unary k W D) where
  p : Window k W
  sub : ∀ y, p.R y → c.p.Y y
  cap : p.Captures (times (times H (pairData b.L K)) (alone U))
  ready : p.Ready (A1 H b.L K c.T)

theorem First.rows (b : First m H) : SmallRows b.L := by
  intro i
  refine (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt (b.hn i)
  rintro _ ⟨y,z,rfl⟩
  obtain ⟨w,h⟩ := b.rep y z i
  exact ⟨![z,w,y],h⟩

variable [IWO M W]

theorem start (m : Scheme k W) (d : Narrow H) : Nonempty (First m H) := by
  obtain ⟨p,h,s,c⟩ := m.first B H d
  obtain ⟨L,r,q⟩ := s.ready.extend m.a m.v d.take3
  exact ⟨⟨p,h,c,d,L,r,q⟩⟩

omit [LinearOrder W] in
theorem triple_in {Z : W → Prop} {x y z : W} (a : Z x) (b : Z y) (c : Z z) :
    Within Z ![x,y,z] := by
  intro i
  fin_cases i
  · exact a
  · exact b
  exact c

omit [Small M B] [IWO M W] in
theorem move_mid {Z : W → Prop} {x y z w : W} (d : Slot Z y w) (a : Z x) (c : Z z) :
    move y w ![x,y,z] = ![x,w,z] := by
  funext i
  fin_cases i
  · exact d.fixed a
  · exact here y w
  exact d.fixed c

theorem advance (b : First m H) (d : SmallRows K) : Nonempty (Second b K) := by
  have n := b.hn.times m.a (narrow_pair m.a b.rows d)
  obtain ⟨p,j,w,g⟩ := m.next 1 b.p b.key _ _ n
  have r : p.Ready (A0 H b.L) := by
    refine b.ready.transport m.a w b.cap ?_
    intro y v x Z l z u i h t
    have e := t ![z,v,y] (triple_in (.inr u) (.inl rfl) (.inr (.inl rfl)))
    rw [move_mid l u (.inl rfl)] at e
    exact ⟨trivial,e.trans h.2⟩
  obtain ⟨T,v,e⟩ := r.extend m.a m.v (few_pair m.a b.rows d)
  exact ⟨⟨p,j,w.sub,g,n,T,v,e⟩⟩

theorem finish (c : Second b K) {U : Unary k W D} (d : SmallColumns U) :
    Nonempty (Third c U) := by
  obtain ⟨p,_,w,g⟩ := m.next 0 c.p c.key _ _ (c.hn.times m.a d.alone)
  refine ⟨⟨p,w.sub,g,c.ready.transport m.a w c.cap ?_⟩⟩
  intro y v x Z l z u i h t
  have e := t ![z,v,y] (triple_in (.inr u) (.inl rfl) (.inr (.inl rfl)))
  have f := t ![y,v,y] (triple_in (.inr (.inl rfl)) (.inl rfl) (.inr (.inl rfl)))
  rw [move_mid l u (.inl rfl)] at e
  rw [move_mid l (.inl rfl) (.inl rfl)] at f
  exact ⟨⟨trivial,(congrArg Prod.fst e).trans h.1.2⟩,(congrArg Prod.snd f).trans h.2⟩

end
end Puente.Points
