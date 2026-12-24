import Certificado.Potencia

/-! A transitive support closed under pairs and powers. No rank initial
segment and no standard natural-number quantification are needed. -/
namespace Puente
open Filter Trace
noncomputable section

variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M}

def incl (x y : M) : Prop := ∀ a, a ε x → a ε y

@[fun_prop] theorem Df.incl {x y : A → M} (dx : Df M x) (dy : Df M y) :
    Df M (fun a => Puente.incl (x a) (y a)) := by unfold Puente.incl; fun_prop

theorem incl.refl (x : M) : incl x x := fun _ h => h
theorem incl.trans {x y z : M} (h : incl x y) (g : incl y z) : incl x z := fun a e => g _ (h a e)
theorem incl.pow {x y : M} (h : incl x y) : incl (pow x) (pow y) :=
  fun _ e => mem_pow.mpr ((show incl _ x from mem_pow.mp e).trans h)

structure Sky.Full (t : Sky k) : Prop where
  pair : ∀ {x y}, x ε t.Y → y ε t.Y → upair x y ε t.Y
  join : ∀ {x y}, x ε t.Y → y ε t.Y → un x y ε t.Y
  powers : ∀ {x}, x ε t.Y → pow x ε t.Y

theorem Super.full (h : Super k) (B : M) : ∃ t : Sky k, t.Full ∧ B ε t.Y := by
  obtain ⟨T,bt,tr⟩ := exists_trans B
  obtain ⟨g,dg,h0,hs⟩ := Om.rec_ex' (M := M) T (F := fun _ y => pow y) (by fun_prop)
  have st : ∀ n : Om M, incl (g n) (g (Om.succ n)) := by
    refine Om.ind (p := fun n => incl (g n) (g (Om.succ n))) (by fun_prop) ?_ ?_
    · rw [hs,h0]
      exact fun _ e => mem_pow.mpr (fun z hz => tr _ z e hz)
    · intro n ih
      rw [hs (Om.succ n)]
      conv => lhs; rw [hs]
      exact ih.pow
  have base : ∀ n : Om M, incl T (g n) :=
    Om.ind (p := fun n => incl T (g n)) (by fun_prop)
      (by rw [h0]; exact incl.refl _) (fun n ih => ih.trans (st n))
  have both : ∀ n m, ∃ l, incl (g n) (g l) ∧ incl (g m) (g l) := by
    refine Om.ind (p := fun n => ∀ m, ∃ l, incl (g n) (g l) ∧ incl (g m) (g l))
      (by fun_prop) (fun m => ⟨m,by rw [h0]; exact base m,incl.refl _⟩) ?_
    intro n ih m
    obtain ⟨l,e,f⟩ := ih m
    exact ⟨Om.succ l,by rw [hs,hs]; exact e.pow,f.trans (st l)⟩
  obtain ⟨Y,hy⟩ := iUnion_ex dg
  have ty : ∀ {x y}, x ε Y → y ε x → y ε Y := by
    intro x y hx ey
    obtain ⟨n,hn⟩ := (hy x).mp hx
    have e := st n x hn
    rw [hs] at e
    exact (hy y).mpr ⟨n,mem_pow.mp e _ ey⟩
  obtain ⟨D,u⟩ := h.localMeasure Y
  let t : Sky k := ⟨Y,ty,D,u⟩
  refine ⟨t,⟨?_,?_,?_⟩,(hy B).mpr ⟨Om.zero,base _ _ bt⟩⟩
  · intro x y hx he
    obtain ⟨n,hn⟩ := (hy x).mp hx
    obtain ⟨m,hm⟩ := (hy y).mp he
    obtain ⟨l,e,f⟩ := both n m
    refine (hy _).mpr ⟨Om.succ l,?_⟩
    rw [hs,mem_pow]
    intro a ha
    rcases mem_upair.mp ha with rfl|rfl
    · exact e _ hn
    · exact f _ hm
  · intro x y hx he
    obtain ⟨n,hn⟩ := (hy x).mp hx
    obtain ⟨m,hm⟩ := (hy y).mp he
    obtain ⟨l,e,f⟩ := both n m
    have a := st l _ (e _ hn)
    have b := st l _ (f _ hm)
    rw [hs,mem_pow] at a b
    refine (hy _).mpr ⟨Om.succ l,?_⟩
    rw [hs,mem_pow]
    exact fun z hz => (mem_un.mp hz).elim (a z) (b z)
  · intro x hx
    obtain ⟨n,hn⟩ := (hy x).mp hx
    have l := st n x hn
    rw [hs] at l
    refine (hy _).mpr ⟨Om.succ (Om.succ n),?_⟩
    rw [hs,hs,mem_pow]
    exact (show incl x (g n) from mem_pow.mp l).pow

namespace Sky
variable {t : Sky k} {x y : M}

theorem Full.pr (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) : Puente.pr x y ε t.Y :=
  g.pair (g.pair hx hx) (g.pair hx hy)

theorem Full.subset (g : t.Full) (hy : y ε t.Y) (e : incl x y) : x ε t.Y :=
  t.trans (g.powers hy) (mem_pow.mpr e)

theorem upair_eq {s : M} (hx : x ε s) (hy : y ε s) :
    pi s (upair x y) = upair (pi s x) (pi s y) := by
  apply set_ext
  intro b
  rw [mem_upair,Trace.mem]
  constructor
  · rintro ⟨a,h,_,rfl⟩
    rcases mem_upair.mp h with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨x,mem_upair.mpr (.inl rfl),hx,rfl⟩
    · exact ⟨y,mem_upair.mpr (.inr rfl),hy,rfl⟩

theorem Full.code (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (Puente.pr x y) = Puente.pr (pi s.val x) (pi s.val y) := by
  filter_upwards [t.fine hx,t.fine hy,t.fine (g.pair hx hx),t.fine (g.pair hx hy)]
    with s a b c d
  unfold Puente.pr
  rw [upair_eq c d,upair_eq a a,upair_eq a b]

end Sky
end
end Puente
