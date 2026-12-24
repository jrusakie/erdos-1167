import Certificado.Homogeneidad

/-! Definability and size of the union in the final model. We send
each old ordinal to the point with that index in a sufficiently long
group. Points of distinct groups are distinct by their order. -/
namespace Puente.Mag.Levels.Tree
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} {r : Layout d}
  {G : GenericFilter c.Forcing} [g : Fact (Gen M G)]
  (T : Tree r G) {i j : χ.V} {x y : k.V}

theorem distinct (h : x < T.level i) (f : y < T.level j) (e : T.pt i x = T.pt j y) : x = y := by
  rcases lt_trichotomy i j with u|rfl|u
  · exact ((T.between u h f).ne e).elim
  · exact (T.col_mono _).injective e
  exact ((T.between u f h).ne e.symm).elim

def point (i : Ck M G χ.V) (x : Ck M G k.V) : Ck M G W := up (T.pt (dn i) (dn x))
def ht (i : Ck M G χ.V) : Ck M G k.V := up (T.level (dn i))

theorem df_point : Df (Ext M G)
    (fun z : Ck M G χ.V × Ck M G k.V => T.point z.1 z.2) := by
  have v := (Df.lift (G := G) r.df_mid).comp
    (Df.pr₂.comp (T.df.pair (Df.lift T.centre_df)))
  have d : Df M (fun z : Column k W × k.V => z.1 z.2) := by fun_prop
  exact (Df.lift d).comp (Df.pr₂.comp ((v.comp Df.fst').pair Df.snd'))

def union (z : Ck M G W) :=
  ∃ i : Ck M G χ.V, ∃ x : Ck M G k.V, x < T.ht i ∧ T.point i x = z

theorem df_union : Df (Ext M G) T.union := by
  have f := T.df_point
  have h : Df (Ext M G) T.ht := T.df
  unfold union
  fun_prop

theorem large : target G k ≤ num (Ext M G) T.union := by
  have f := T.df_point
  have h : Df (Ext M G) T.ht := T.df
  obtain ⟨b,db,t⟩ := choice (M := Ext M G) (R := fun x j => x < T.ht j)
    (by fun_prop) (fun x => by
      obtain ⟨i,u⟩ := T.wide (dn x)
      exact ⟨up i,u⟩)
  refine (num_all (M := Ext M G) (α := Ck M G k.V)).symm.trans_le
    (num_inj (by fun_prop) T.df_union (f := fun x => T.point (b x) x)
      (by fun_prop) (fun x _ => ⟨b x,x,t x,rfl⟩) ?_)
  intro x _ y _ e
  exact Ck.ext (T.distinct (i := dn (b x)) (j := dn (b y)) (t x) (t y) (congrArg dn e))

theorem homogeneous_union (s : Symmetric3 (d.col G)) (n : NoFour (d.col G) Om.zero)
    {x y z : Ck M G W} (a : T.union x) (b : T.union y) (m : T.union z)
    (u : x < y) (v : y < z) : d.col G (dn x) (dn y) (dn z) = Om.zero := by
  obtain ⟨i,j,h,rfl⟩ := a
  obtain ⟨i',j',h',rfl⟩ := b
  obtain ⟨i'',j'',h'',rfl⟩ := m
  exact T.homogeneous s n (i := dn i) (j := dn i') (l := dn i'')
    (x := dn j) (y := dn j') (z := dn j'') h h' h'' u v

end
end Puente.Mag.Levels.Tree
