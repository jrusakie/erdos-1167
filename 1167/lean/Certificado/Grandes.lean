import Certificado.Coherente

namespace Puente.Mag
open Filter
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M}
  {x : Point k} {i : χ.V}

theorem NM.ultra {U : Weight k} (h : NM χ x U) :
    Ultra (width x) (h.valid.toFilter U) := by
  constructor
  · apply Filter.forall_mem_nonempty_iff_neBot.mp
    rintro s ⟨p,hp,e⟩
    obtain ⟨y,hy⟩ := h.valid.some hp
    exact ⟨y,e y hy⟩
  · have eq : (fun p : Sub k => ∀ᶠ y in h.valid.toFilter U, p y) = U.toFun :=
      funext fun p => propext ((h.valid.eventually p.df).trans (likes_iff U p))
    rw [eq]
    exact U.df
  · intro p d
    rw [h.valid.eventually d,h.valid.eventually d.not,h.valid.compl d]
    exact em _
  · intro I _ _ l p d g
    exact (h.valid.eventually (by fun_prop)).mpr
      (h.meet l d fun j => (h.valid.eventually (d.sec j)).mp (g j))

namespace Sequence
variable {c : Sequence k χ} {p q : Point k → Prop}

theorem Big.mono (h : c.Big x p) (d : Df M q) (e : ∀ y, p y → q y) : c.Big x q :=
  fun i r => r.n.valid.mono (h i r) d e

theorem Big.inter (h : c.Big x p) (g : c.Big x q) : c.Big x (fun y => p y ∧ q y) :=
  fun i r => r.n.valid.inter (h i r) (g i r)

theorem big_all (c : Sequence k χ) (x : Point k) : c.Big x (fun _ => True) :=
  fun _ r => r.n.valid.full

theorem big_meet [Small M A] (l : (∃ i, c.Active x i) → Ic.mk M A < width x)
    {B : A → Point k → Prop} (d : Df M (fun z : A × Point k => B z.1 z.2))
    (h : ∀ a, c.Big x (B a)) : c.Big x (fun y => ∀ a, B a y) :=
  fun i r => r.n.meet (l ⟨i,r⟩) d (fun a => h a i r)

theorem big_shrink [Small M A] {r : A → Prop} (dr : Df M r)
    (l : (∃ i, c.Active x i) → num M r < width x)
    {B : A → Point k → Prop} (d : Df M (fun z : A × Point k => B z.1 z.2))
    (h : ∀ a, r a → c.Big x (B a)) : c.Big x (fun y => ∀ a, r a → B a y) := by
  intro i e
  have n := e.n
  apply (n.valid.eventually (by fun_prop)).mp
  exact n.ultra.shrink dr (l ⟨i,e⟩) B d fun a ha =>
    (n.valid.eventually (d.sec a)).mpr (h a ha i e)

theorem Big.reflect (h : c.Big x p) (d : Df M p) : c.Big x (fun y => c.Big y p) := by
  intro i r
  have n := r.n
  have m : ∀ᶠ y in n.valid.toFilter (c.U x i), ∀ j, j < i → Likes (c.U y j) p := by
    refine n.ultra.shrink (by fun_prop) ((Ic.V_lt i).trans ((Ic.lt_exp _).trans n.large))
      (fun j y => Likes (c.U y j) p) (by fun_prop) ?_
    intro j l
    apply (n.valid.eventually (by fun_prop)).mpr
    have e := (c.coh _ _ r _ l ⟨p,d⟩).mp ((likes_iff _ _).mp (h j (r.lower l)))
    exact n.valid.mono e (by fun_prop) fun _ u => (likes_iff _ ⟨p,d⟩).mpr u
  have v := (n.valid.eventually (by fun_prop)).mp m
  refine n.valid.mono (n.valid.inter (n.valid.inter n.lt (c.rank x i r)) v) (by fun_prop) ?_
  intro y g j s
  exact g.2 j ((s.at_lt (g.1.1.trans_le (below x))).trans_eq g.1.2)

theorem Big.some (h : c.Big x p) (l : c.Active x i) : ∃ y, p y ∧ c.o y = i :=
  l.n.valid.some (l.n.valid.inter (h _ l) (c.rank _ _ l))

end Sequence
end
end Puente.Mag
