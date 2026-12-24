import Certificado.RangosCero

/-! The first direction of the rank triangle. In the fixed generic
extension we choose three points converging to the same centre. -/
namespace Puente
noncomputable section

def NoFour {W S : Type} [LinearOrder W] (F : W → W → W → S) (o : S) :=
  ∀ x y z u, x < y → y < z → z < u → ∀ s, F x y z = s → F x y u = s →
    F x z u = s → F y z u = s → s = o

structure Symmetric3 {W S : Type} (F : W → W → W → S) : Prop where
  swap : ∀ x y z, F x y z = F y x z
  turn : ∀ x y z, F x y z = F z x y

namespace Mag.Levels
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} {r : Layout d}
  {G : GenericFilter c.Forcing} [g : Fact (Gen M G)]
  {b i j : χ.V} {a f t : k.V} {x : W}

omit g in
theorem Late.earlier (l : Late r G b a) (u : Late r G i f) (s : b < i)
    (m : r.P.R a x) : r.P.before f x :=
  r.P.earlier ((l.live.mark.lt u.live.mark).mpr s) m

theorem left_zero (h : NoFour (d.col G) Om.zero) (u : Late r G b a)
    (v : Late r G i f) (w : Late r G j t) (bi : b < i) (ij : i < j)
    (e : Triangle (d.mat G r.y) b i j) :
    (d.mat G r.y b).1 i = Om.zero := by
  let x := r.mid a r.y (index c b)
  let y := r.mid f r.y (index c i)
  let z := r.mid t r.y (index c j)
  have ex := u.mid (r.P.root _) r.midY (u.lt b)
  have ey := v.mid (r.P.root _) r.midY (v.lt i)
  have ez := w.mid (r.P.root _) r.midY (w.lt j)
  have ax : r.P.R a x := r.in_mid (r.P.root _) (u.lt b)
  have fy : r.P.R f y := r.in_mid (r.P.root _) (v.lt i)
  have x1 := r.past1 (u.earlier v bi ax) ex.gap.1 ex.gap.2.1.ne (index c i)
  have x2 := r.past1 (u.earlier w (bi.trans ij) ax) ex.gap.1 ex.gap.2.1.ne (index c j)
  have y2 := r.past1 (v.earlier w ij fy) ey.gap.1 ey.gap.2.1.ne (index c j)
  have xy : x < y := ey.gap.2.2 _ x1 ex.gap.2.1
  have yz : y < z := ez.gap.2.2 _ y2 ey.gap.2.1
  have m : d.col G x y r.y = (d.mat G r.y b).1 i := by
    exact (ey.near x x1).trans (congrArg (fun r : Row χ => r i) ex.centre.1)
  refine h x y z r.y xy yz ez.gap.2.1 _ ((ez.same x x2 y y2).trans m) m ?_ ?_
  · exact (ez.near x x2).trans ((congrArg (fun r : Row χ => r j) ex.centre.1).trans e.1.symm)
  exact (ez.near y y2).trans ((congrArg (fun r : Row χ => r j) ey.centre.1).trans e.2.1.symm)

end Mag.Levels
end
end Puente
