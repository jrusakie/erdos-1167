import Certificado.TrianguloDerecho

/-! A ground sequence of zero ranks and the corresponding cofinal
sequence of levels in the generic extension. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} (r : Layout d)
  (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem select_ranks (reg : χ.Regular) {b : χ.V} {A : Matrix χ}
    (m : ∀ i, ∃ t, i < t ∧ Zeros A b t) :
    ∃ v : Fn M χ.V χ.V, StrictMono v ∧ ∀ j, b < v j ∧ j < v j ∧ Zeros A b (v j) := by
  obtain ⟨f,df,u⟩ := choice (M := M) (R := fun i t => max b i < t ∧ Zeros A b t)
    (by unfold Zeros; fun_prop) (fun i => m (max b i))
  obtain ⟨p,dp,_,l,h⟩ := Ic.spaced reg.inf
    (fun i : χ.V => (Ic.V_lt i).trans_eq reg.eq.symm) Df.id df
  have q (x) := (le_max_right b (p x)).trans_lt (u (p x)).1
  exact ⟨⟨fun x => f (p x),by fun_prop⟩,fun _ y a => (h _ _ a).trans (q y),
    fun j => ⟨(le_max_left _ _).trans_lt (u _).1,(l j).trans_lt (q j),(u _).2⟩⟩

structure Tree (r : Layout d) (G : GenericFilter c.Forcing) [Fact (Gen M G)] where
  b : χ.V
  a : k.V
  base : Late r G b a
  v : Fn M χ.V χ.V
  level : χ.V → k.V
  df : Df (Ext M G) (fun j : Ck M G χ.V => (up (level (dn j)) : Ck M G k.V))
  wide : ∀ x, ∃ j, x < level j
  mono : StrictMono level
  above : ∀ j, a < level j
  late : ∀ j, Late r G (v j) (level j)
  zeros : ∀ j, Zeros (d.mat G r.y) b (v j)

theorem tree (s : Symmetric3 (d.col G)) (h : NoFour (d.col G) Om.zero)
    (reg : χ.Regular) (gap : (Ic.omega M).exp < χ) : Nonempty (Tree r G) := by
  obtain ⟨b,t⟩ := tail r G
  obtain ⟨i,u,m⟩ := good_rank s h t reg gap
  obtain ⟨v,j,w⟩ := select_ranks reg m
  obtain ⟨a,e⟩ := here G i
  obtain ⟨f,df,y,z,k0⟩ := climbs G
  let L (x : χ.V) := dn (f (up (v x)))
  have g (x) : Here G (v x) (L x) := k0 (up (v x))
  refine ⟨⟨i,a,t i u a e,v,L,df.comp (Df.lift v.df),?_,?_,?_,?_,fun x => (w x).2.2⟩⟩
  · intro x
    obtain ⟨l,r⟩ := z (up x)
    exact ⟨dn l,r.trans (y (show l < up (v (dn l)) from (w _).2.1))⟩
  · exact fun _ _ r => ((g _).lt (g _)).mpr (j r)
  · exact fun x => (e.lt (g x)).mpr (w _).1
  exact fun x => t _ (u.trans (w _).1) _ (g x)

end
end Puente.Mag.Levels
