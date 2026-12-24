import Certificado.TrianguloIzquierdo

/-! The other direction uses all three columns successively, with
each new point serving as the centre for the next move. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} {r : Layout d}
  {G : GenericFilter c.Forcing} [g : Fact (Gen M G)]
  {b i j : χ.V} {a f t : k.V} {x : W}

theorem right_zero (s : Symmetric3 (d.col G)) (h : NoFour (d.col G) Om.zero)
    (u : Late r G b a) (v : Late r G i f) (w : Late r G j t)
    (bi : b < i) (ij : i < j) (e : Triangle (d.mat G r.y) b i j) :
    (d.mat G r.y b).2 i = Om.zero := by
  let x := r.high a (index c b)
  let y := r.mid f x (index c i)
  let z := r.low t y (index c j)
  obtain ⟨ex,jx⟩ := u.top (u.lt b)
  have ax : r.P.R a x := r.in_high (u.lt b)
  have yx := u.earlier v bi ax
  have tx := u.earlier w (bi.trans ij) ax
  have xm : d.mid.p.Y x := d.hi.sub _ ex.gap.1
  have ey := v.mid yx xm (v.lt i)
  have fy : r.P.R f y := r.in_mid yx (v.lt i)
  have ez := w.low (v.earlier w ij fy) (d.mid.sub _ ey.gap.1) (w.lt j)
  have xr : x < r.y := ex.gap.2.1
  have yx' : y < x := ey.gap.2.1
  have zy : z < y := ez.gap.2.1
  have ry := r.past1 (r.P.root f) r.midR xr.ne' (index c i)
  have rz : r.Z0 t y (index c j) r.y :=
    ⟨r.lowR,(yx'.trans xr).ne',.inl (r.P.root _)⟩
  have xz : r.Z0 t y (index c j) x :=
    ⟨d.lo.p.sub _ (d.mid.sub _ (d.mid.p.sub _ xm)),yx'.ne',.inl tx⟩
  have mx : d.rowVal G x r.y = (d.mat G r.y b).2 := ex.centre.2
  have my : d.rowVal G y r.y = (d.mat G r.y b).2 := (ey.right _ ry).trans mx
  have yv : d.rowVal G y x = (d.mat G r.y i).2 :=
    ey.centre.2.trans (congrArg (fun m : Matrix χ => (m i).2) jx)
  have g : d.col G y x r.y = (d.mat G r.y b).2 i :=
    (s.turn _ _ _).trans ((ey.near _ ry).trans (congrArg (fun p : Row χ => p i) mx))
  refine h z y x r.y zy yx' xr _ ?_ ?_ ?_ g
  · exact (s.turn _ _ _).trans ((ez.near _ xz).trans
      ((congrArg (fun p : Row χ => p j) yv).trans e.2.2.2.symm))
  · exact (s.turn _ _ _).trans ((ez.near _ rz).trans
      ((congrArg (fun p : Row χ => p j) my).trans e.2.2.1.symm))
  exact (s.turn x r.y z).symm.trans ((ez.same x xz _ rz).trans ((s.turn x r.y y).trans g))

theorem good_rank (s : Symmetric3 (d.col G)) (h : NoFour (d.col G) Om.zero)
    (l : Tail r G b) (reg : χ.Regular) (gap : (Ic.omega M).exp < χ) :
    ∃ i, b < i ∧ ∀ j, ∃ t, j < t ∧ Zeros (d.mat G r.y) i t := by
  refine zeros_frequent reg gap _ b ?_
  intro x y z u v w e
  obtain ⟨a,ma⟩ := here G x
  obtain ⟨f,mf⟩ := here G y
  obtain ⟨t,mt⟩ := here G z
  have hx := l _ u _ ma
  have hy := l _ (u.trans v) _ mf
  have hz := l _ (u.trans (v.trans w)) _ mt
  exact ⟨left_zero h hx hy hz v w e,right_zero s h hx hy hz v w e⟩

end
end Puente.Mag.Levels
