import Fragmento.Cotas

/-! The code of the entire preparation, the relevant names, and the
finite power bound simultaneously fit in one support. -/
namespace Puente.Bounded
open Prepare
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {b : Ic M}

def topSize (c : Schedule M) := c.k.tower (c.depth+6)
theorem top_ge (c : Schedule M) : c.k ≤ topSize c := c.k.tower_ge _

def atoms (c : Schedule M) : M :=
  un (topSize c).set c.poset

def letters (c : Schedule M) : M :=
  pairSpace (pow (topSize c).set)
    (pow (pairSpace c.poset (pairSpace (coords c.depth (topSize c).set) (all M Prop))))

theorem letters_bound (c : Schedule M) :
    incl (sUn (img (c.alphabet c.L))) (letters c) := by
  intro z hz
  obtain ⟨y,hy,hyz⟩ := mem_sUn.mp hz
  obtain ⟨i,rfl⟩ := (mem_img (by fun_prop : Df M (c.alphabet c.L))).mp hy
  obtain ⟨t,ht,rfl⟩ := mem_tag.mp hyz
  have e : incl i.val.set (topSize c).set :=
    Ic.subset (i.property.2.1.trans (top_ge _))
  have a : incl (c.L i) c.poset :=
    fun _ h => c.mem.mpr (Schedule.low_valid h)
  have f : incl (pool (c.L i) (c.W i)) (pow (pairSpace c.poset (pairSpace (coords c.depth (topSize c).set) (all M Prop)))) :=
    (pool_sub _ _).trans (((rectangle_sub _ _).trans (pair_sub a ((rectangle_sub _ _).trans
      (pair_sub (coords_sub e _) (incl.refl _))))).pow)
  exact mem_pairSpace (mem_pow.mpr e) (f _ ht)

theorem fits (c : Schedule M) : Fits (atoms c) (letters c) := by
  have x : Fits (atoms c) (topSize c).set := fit_base (incl.left _ _)
  have y : Fits (atoms c) c.poset := fit_base (incl.right _ _)
  exact x.powers.pairs (y.pairs ((x.coords _).pairs (fit_bits _))).powers

theorem atoms_size (c : Schedule M) : Ic.card (atoms c) ≤ topSize c := by
  have e := c.high.inf.trans (top_ge c)
  exact Ic.card_un e (Ic.card_set _).le c.poset_size

theorem transitive (c : Schedule M) (n : ℕ) (g : incl (letters c) (grow (atoms c) n)) :
    TransSet (grow (atoms c) n) := by
  apply grow_trans
  intro x hx z hz
  rcases mem_un.mp hx with l|l
  · exact grow_base n _ (mem_un.mpr (.inl ((topSize c).on.1 _ l _ hz)))
  exact g _ (letters_bound c _ (mem_pow.mp (c.bounded (c.mem.mp l)) _ hz))

theorem enclosure (u : Bound c.k b) :
    ∃ t : Sky c.k, Schedule.Base c t ∧ (topSize c).set ε t.Y := by
  obtain ⟨n,d⟩ := fits c
  have lt := (atoms_size c).trans_lt (u.limit.tower u.strict _)
  obtain ⟨t,f,inclT⟩ := u.enclose (transitive c n d) (grow_lt u lt n)
  have w : atoms c ε t.Y := f.subset inclT (grow_base n)
  have hx : (topSize c).set ε t.Y := f.subset w (incl.left _ _)
  have hk : c.k.set ε t.Y := f.subset hx (Ic.subset (top_ge c))
  refine ⟨t,⟨f,hk,?_⟩,hx⟩
  exact f.powers (f.subset inclT ((letters_bound c).trans d))

end
end Puente.Bounded
