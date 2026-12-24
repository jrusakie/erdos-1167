import Certificado.TuplasMarcadas

/-! Interpretation of the local test in the Cohen extension. -/
namespace Puente.Cohen
open StdTypes Tuples Checked Points OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Small M X] [Cod M W] [Small M W]
  [LinearOrder W] {k : Ic M} {G : GenericFilter (Cohen k X)} [Fact (Gen M G)]

structure Scene (k : Ic M) (X W : Type) [Cod M X] [Cod M W] [Small M W] [LinearOrder W] where
  R : Fn M W Prop
  Y : Fn M W Prop
  D : Axes k X W
  sub : ∀ x, Y x → R x
  ne : ∃ x, Y x
  rich : ∀ y, Y y → Plenty k R y
  eqs : Pattern R D

namespace Scene

structure After (p q : Scene k X W) : Prop where
  sub : ∀ y, q.R y → p.Y y
  layer : Layer p.D q.D p.R q.R

variable (p : Scene k X W) (u : Indexing G k)

def view : Window (target G k) (Ck M G W) where
  R := ⟨fun x => p.R (dn x),Df.pred p.R.df⟩
  Y := ⟨fun x => p.Y (dn x),Df.pred p.Y.df⟩
  T := ⟨fun z => bit G (p.D (descend z.1) (dn (u.back z.2))),by
    have d : Df M (fun x : Task k W => p.D x.1 x.2) := by fun_prop
    exact (df_bit G).comp ((Df.lift d).comp (Df.pr₂.comp
      ((df_descend.comp Df.fst').pair (u.back.df.comp Df.snd'))))⟩
  sub := fun _ h => p.sub _ h
  ne := ⟨up p.ne.choose,p.ne.choose_spec⟩

theorem gap_iff {y w : Ck M G W} {Z : Ck M G W → Prop} :
    Gap (p.view u).R y Z w ↔ Gap p.R (dn y) (fun x => Z (up x)) (dn w) :=
  ⟨fun h => ⟨h.1,h.2.1,fun x => h.2.2 (up x)⟩,
    fun h => ⟨h.1,h.2.1,fun x => h.2.2 (dn x)⟩⟩

omit [Cod M W] [Small M W] [LinearOrder W] [Fact (Gen M G)] in
theorem pull_add {y : Ck M G W} {Z : Ck M G W → Prop} :
    (fun x => add Z y (up x)) = add (fun x => Z (up x)) (dn y) :=
  funext fun _ => propext ⟨fun h => h.imp_left (congrArg dn),
    fun h => h.imp_left (fun e => Ck.ext e)⟩

theorem close_iff {y w : Ck M G W} {Z : Ck M G W → Prop} {b : (target G k).V} :
    (p.view u).Close y w Z b ↔ Shadow G p.D (dn y) (dn w)
      (fun x => Z (up x)) (dn (u.back b)) := by
  constructor
  · intro h t i m l
    have g : u.out (up i) < b := (u.lt).mp (by rw [u.left]; exact l)
    have d := h (ascend t) _ (fun j => (m j).imp_left (fun e => Ck.ext e)) g
    change bit G (p.D (descend (move y w (ascend t))) (dn (u.back (u.out (up i))))) =
      bit G (p.D t (dn (u.back (u.out (up i))))) at d
    rw [moved,u.left] at d
    exact d
  intro h t i m l
  change bit G (p.D (descend (move y w t)) (dn (u.back i))) =
    bit G (p.D (descend t) (dn (u.back i)))
  rw [moved]
  exact h _ _ (fun j => (m j).imp_left (congrArg dn)) (u.lt.mpr l)

end Scene
end
end Puente.Cohen
