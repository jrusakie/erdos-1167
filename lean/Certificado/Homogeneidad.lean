import Certificado.Grupos

/-! The three remaining distributions of a triple among the groups. -/
namespace Puente.Mag.Levels.Tree
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} {r : Layout d}
  {G : GenericFilter c.Forcing} [g : Fact (Gen M G)]
  (T : Tree r G) {i j l : χ.V} {x y z : k.V}

theorem one_two (h : x < T.level i) (f : y < T.level j) (m : z < T.level j)
    (u : i < j) (v : y < z) :
    d.col G (T.pt i x) (T.pt j y) (T.pt j z) = Om.zero := by
  rw [(T.inside m).same _ (T.before u h z) _ (T.previous_pt j v),
    (T.inside f).near _ (T.before u h y)]
  exact T.away u.ne h j

theorem two_one (s : Symmetric3 (d.col G))
    (h : x < T.level i) (f : y < T.level i) (m : z < T.level j)
    (u : i < j) (v : x < y) :
    d.col G (T.pt i x) (T.pt i y) (T.pt j z) = Om.zero := by
  rw [(T.inside m).same _ (T.before u h z) _ (T.before u f z),s.turn,
    (T.inside f).same _ (T.other u.ne y) _ (T.previous_pt i v),
    (T.inside h).near _ (T.other u.ne x)]
  exact T.vanish u.ne' i

theorem different (s : Symmetric3 (d.col G)) (n : NoFour (d.col G) Om.zero)
    (h : x < T.level i) (f : y < T.level j) (m : z < T.level l)
    (u : i < j) (v : j < l) :
    d.col G (T.pt i x) (T.pt j y) (T.pt l z) = Om.zero := by
  rw [(T.inside m).same _ (T.before (u.trans v) h z) _ (T.before v f z),s.turn,
    (T.inside f).same _ (T.other v.ne y) _ (T.before u h y),s.turn,
    (T.inside h).same _ (T.other u.ne x) _ (T.other (u.trans v).ne x),s.turn]
  exact T.zero n u v

theorem homogeneous (s : Symmetric3 (d.col G)) (n : NoFour (d.col G) Om.zero)
    (h : x < T.level i) (f : y < T.level j) (m : z < T.level l)
    (u : T.pt i x < T.pt j y) (v : T.pt j y < T.pt l z) :
    d.col G (T.pt i x) (T.pt j y) (T.pt l z) = Om.zero := by
  have b := T.groups_le f m v
  rcases (T.groups_le h f u).eq_or_lt with rfl|e
  · have xy := (T.col_mono _).lt_iff_lt.mp u
    rcases b.eq_or_lt with rfl|g
    · exact T.one_group n f m xy ((T.col_mono _).lt_iff_lt.mp v)
    exact T.two_one s h f m g xy
  rcases b.eq_or_lt with rfl|g
  · exact T.one_two h f m e ((T.col_mono _).lt_iff_lt.mp v)
  exact T.different s n h f m e g

end
end Puente.Mag.Levels.Tree
