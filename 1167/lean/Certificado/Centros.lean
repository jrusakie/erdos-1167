import Certificado.RamasMag

/-! The centres form an increasing homogeneous sequence. Both directed
pair values are read at the same rank. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} {r : Layout d}
  {G : GenericFilter c.Forcing} [g : Fact (Gen M G)]
  {i j l : χ.V}

theorem four_zero (h : NoFour (d.col G) Om.zero) {x : χ.V → W} (f : StrictMono x) {o : Om M}
    (m : ∀ i j l, i < j → j < l → d.col G (x i) (x j) (x l) = o) : o = Om.zero := by
  obtain ⟨i⟩ := χ.V_pos c.high.le
  obtain ⟨j,b⟩ := Ic.later c.high i
  obtain ⟨l,e⟩ := Ic.later c.high j
  obtain ⟨z,t⟩ := Ic.later c.high l
  exact h _ _ _ _ (f b) (f e) (f t) _ (m i j l b e) (m i j z b (e.trans t))
    (m i l z (b.trans e) t) (m j l z e t)

namespace Tree
variable (T : Tree r G)

def centre (i : χ.V) := r.high T.a (index c i)

theorem centre_df : Df M T.centre :=
  (r.high T.a).df.comp (index_df c)

theorem increasing : StrictMono T.centre :=
  (r.high_strict T.a).comp (index_mono c)

theorem info (i : χ.V) : Full d G d.hi.p.R (r.Z2 T.a (index c i)) r.y (T.centre i) T.b :=
  (T.base.top (T.base.lt i)).1

theorem member (i : χ.V) : d.mid.p.Y (T.centre i) := d.hi.sub _ (T.info i).gap.1

theorem vertex (i : χ.V) : d.mid.p.R (T.centre i) := d.mid.p.sub _ (T.member i)

theorem base_vertex (i : χ.V) : r.P.R T.a (T.centre i) := r.in_high (T.base.lt i)

theorem previous (i j : χ.V) : r.P.before (T.level i) (T.centre j) :=
  r.P.earlier (T.above i) (T.base_vertex j)

theorem seen (u : i < j) : r.Z2 T.a (index c j) (T.centre i) :=
  r.prev2 (index_mono c u) _

theorem directed (u : i < j) :
    d.rowVal G (T.centre j) (T.centre i) = (d.mat G r.y T.b).1 ∧
    d.rowVal G (T.centre i) (T.centre j) = (d.mat G r.y T.b).2 := by
  have v := T.seen u
  exact ⟨((T.info j).right _ v).trans (T.info i).centre.1,
    ((T.info j).left _ v).trans (T.info i).centre.2⟩

theorem colour (u : i < j) (v : j < l) :
    d.col G (T.centre i) (T.centre j) (T.centre l) = (d.mat G r.y T.b).1 T.b := by
  rw [(T.info l).same _ (T.seen (u.trans v)) _ (T.seen v),
    (T.info j).near _ (T.seen u),(T.info i).centre.1]

theorem zero (h : NoFour (d.col G) Om.zero) (u : i < j) (v : j < l) :
    d.col G (T.centre i) (T.centre j) (T.centre l) = Om.zero :=
  (T.colour u v).trans (four_zero h T.increasing (fun _ _ _ => T.colour))

theorem vanish (e : i ≠ j) (l : χ.V) :
    d.rowVal G (T.centre j) (T.centre i) (T.v l) = Om.zero := by
  rcases lt_or_gt_of_ne e with u|u
  · rw [(T.directed u).1]
    exact (T.zeros l).1
  rw [(T.directed u).2]
  exact (T.zeros l).2

end Tree
end
end Puente.Mag.Levels
