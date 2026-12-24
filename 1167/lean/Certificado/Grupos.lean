import Certificado.Centros

/-! The groups on the chosen cofinal subsequence have disjoint
successive positions. Their internal sizes need not be preserved by
the extension: the point maps themselves are available. -/
namespace Puente.Mag.Levels.Tree
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} {r : Layout d}
  {G : GenericFilter c.Forcing} [g : Fact (Gen M G)]
  (T : Tree r G) {i j l : χ.V} {x y z : k.V}

def pt (i : χ.V) (x : k.V) := r.mid (T.level i) (T.centre i) x
def prior (i : χ.V) (x : k.V) := r.Z1 (T.level i) (T.centre i) x

theorem col_mono (i : χ.V) : StrictMono (T.pt i) :=
  r.mid_strict _ (T.member i)

theorem inside (h : x < T.level i) :
    Full d G d.mid.p.R (T.prior i x) (T.centre i) (T.pt i x) (T.v i) :=
  (T.late i).mid (T.previous i i) (T.member i) h

theorem step (h : x < T.level i) : T.pt i x < T.centre i := (T.inside h).gap.2.1

theorem before (e : i < j) (h : x < T.level i) (y : k.V) : T.prior j y (T.pt i x) :=
  r.past1 (r.P.earlier (T.mono e) (r.in_mid (T.previous i i) h))
    (T.inside h).gap.1 ((T.step h).trans (T.increasing e)).ne _

theorem between (e : i < j) (h : x < T.level i) (f : y < T.level j) : T.pt i x < T.pt j y :=
  (T.inside f).gap.2.2 _ (T.before e h y) ((T.step h).trans (T.increasing e))

theorem groups_le (h : x < T.level i) (f : y < T.level j) (e : T.pt i x < T.pt j y) :
    i ≤ j := le_of_not_gt fun l => (T.between l f h).asymm e

theorem other (e : i ≠ j) (x : k.V) : T.prior i x (T.centre j) :=
  r.past1 (T.previous i j) (T.vertex j) (T.increasing.injective.ne e.symm) x

theorem previous_pt (i : χ.V) (e : x < y) : T.prior i y (T.pt i x) :=
  r.prev1 (T.member i) e _

theorem away (e : i ≠ j) (h : x < T.level i) (l : χ.V) :
    d.rowVal G (T.centre j) (T.pt i x) (T.v l) = Om.zero := by
  rw [(T.inside h).left _ (T.other e x)]
  exact T.vanish e l

theorem common (i : χ.V) (x y : k.V) :
    d.rowVal G (T.centre i) (T.pt i x) (T.v i) = d.rowVal G (T.centre i) (T.pt i y) (T.v i) :=
  (T.late i).live.constant (r.mid_result (T.member i) _ x).2 (r.mid_result (T.member i) _ y).2

theorem one_colour (h : y < T.level i) (f : z < T.level i) (u : x < y) (v : y < z) :
    d.col G (T.pt i x) (T.pt i y) (T.pt i z) =
      d.rowVal G (T.centre i) (T.pt i (index c i)) (T.v i) := by
  rw [(T.inside f).same _ (T.previous_pt i (u.trans v)) _ (T.previous_pt i v),
    (T.inside h).near _ (T.previous_pt i u)]
  exact T.common _ _ _

theorem one_group (n : NoFour (d.col G) Om.zero)
    (h : y < T.level i) (f : z < T.level i) (u : x < y) (v : y < z) :
    d.col G (T.pt i x) (T.pt i y) (T.pt i z) = Om.zero :=
  (T.one_colour h f u v).trans (four_zero n ((T.col_mono i).comp (index_mono c))
    (fun _ q r a b => T.one_colour ((T.late i).lt q) ((T.late i).lt r)
      (index_mono c a) (index_mono c b)))

end
end Puente.Mag.Levels.Tree
