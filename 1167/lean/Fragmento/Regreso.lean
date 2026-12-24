import Fragmento.Sentencia

/-!
Return from a normal filter presentation to an actual internal set
of subsets. This direction lets a ground model witness a sentence
after restricting the degree of supercompactness.
-/
namespace Puente.Bounded
open Filter Erdos1167.Certificate
noncomputable section
variable {M : Type} [SetModel M] {K X P : M}
local notation "E" => (SetModel.E (M := M))

def reify (D : Filter (El P)) := pick (pow P) (fun Y => ∀ᶠ x in D, x.val ε Y)

theorem reify_iff {D : Filter (El P)} {k : Ic M} (u : Ultra k D) {Y : M} :
    Y ε reify D ↔ incl Y P ∧ ∀ᶠ x in D, x.val ε Y := by
  have d : Df M (fun Y => ∀ᶠ x in D, x.val ε Y) :=
    u.eventually (p := fun Y x => x.val ε Y) (by fun_prop)
  rw [reify,mem_pick d,mem_pow]
  rfl

theorem reify_mem {D : Filter (El P)} {k : Ic M} (u : Ultra k D) {p : El P → Prop}
    (d : Df M p) (e : ∀ᶠ x in D, p x) : compr p ε reify D :=
  (reify_iff u).mpr ⟨Extract.sub d,e.mono fun _ h => (cd_mem_compr d).mpr h⟩

theorem reify_ultra {D : Filter (El P)} {k : Ic M} (u : Ultra k D) :
    Internal.UltrafilterOn E P (reify D) := by
  have := u.ne
  refine ⟨(reify_iff u).mpr ⟨incl.refl _,Eventually.of_forall fun x => x.property⟩,
    fun Y hY => ?_,fun Y hY Z h g => ?_,fun Y hY Z hZ => ?_,fun Y h => ?_⟩
  · obtain ⟨l,e⟩ := (reify_iff u).mp hY
    obtain ⟨x,hx⟩ := e.exists
    exact ⟨l,_,hx⟩
  · exact (reify_iff u).mpr ⟨g,((reify_iff u).mp hY).2.mono fun _ e => h _ e⟩
  · have v := ((reify_iff u).mp hY).2.and ((reify_iff u).mp hZ).2
    have d : Df M (fun x : El P => x.val ε Y ∧ x.val ε Z) := by fun_prop
    refine ⟨_,reify_mem u d v,fun x hx => ?_,fun x hx => ?_⟩
    · obtain ⟨_,rfl,l,_⟩ := (mem_compr d).mp hx
      exact l
    · obtain ⟨_,rfl,_,l⟩ := (mem_compr d).mp hx
      exact l
  · have d : Df M (fun x : El P => x.val ε Y) := by fun_prop
    rcases u.split _ d with g|g
    · exact .inl ((reify_iff u).mpr ⟨h,g⟩)
    refine .inr ⟨_,reify_mem u d.not g,fun x hx => ?_⟩
    obtain ⟨_,rfl,l⟩ := (mem_compr d.not).mp hx
    exact l

theorem reify_normal {D : Filter (El (pow X))} (u : Normal (Ic.card K) D Extract.elts) :
    Internal.NormalFine E K X (pow X) (reify D) := by
  have a := u.toUltra
  refine ⟨reify_ultra a,fun A hA l => ?_,?_,fun i hi => ?_,fun f h => ?_⟩
  · have m := (Ic.mk_el A).trans_lt (below.mp l)
    let p (x : El (pow X)) := ∀ i : El A, x.val ε i.val
    have d : Df M p := by unfold p; fun_prop
    have g : ∀ᶠ x in D, p x := u.meet m (fun i x => x.val ε i.val)
      (by fun_prop) fun i => ((reify_iff a).mp (hA _ i.property)).2
    refine ⟨_,reify_mem a d g,fun y hy z hz => ?_⟩
    obtain ⟨x,rfl,e⟩ := (mem_compr d).mp hz
    exact e ⟨y,hy⟩
  · have d : Df M (fun x : El (pow X) => Ic.card x.val < Ic.card K) := by fun_prop
    have g : ∀ᶠ x in D, Ic.card x.val < Ic.card K :=
      u.small.mono fun x hx => (Extract.size x).symm.trans_lt hx
    refine ⟨_,reify_mem a d g,fun z hz => ?_⟩
    obtain ⟨_,rfl,l⟩ := (mem_compr d).mp hz
    exact below.mpr l
  · have d : Df M (fun x : El (pow X) => i ε x.val) := by fun_prop
    refine ⟨_,reify_mem a d (u.fine ⟨i,hi⟩),fun z hz => ?_⟩
    obtain ⟨_,rfl,l⟩ := (mem_compr d).mp hz
    exact l
  · let p (i : El X) (x : El (pow X)) := ∀ Y, pr i.val Y ε f → x.val ε Y
    have d : Df M (fun z : El X × El (pow X) => p z.1 z.2) := by unfold p; fun_prop
    have g := u.diag p d (fun i => by
      obtain ⟨Y,hy,unique⟩ := h.1.2 _ i.property
      refine ((reify_iff a).mp (h.2 _ _ i.property hy)).2.mono fun x e Z hz => ?_
      rwa [unique _ (Reading.edge.mpr hz)])
    have r : Df M (fun x : El (pow X) => ∀ i : El X, Extract.elts x i → p i x) := by
      unfold p Extract.elts; fun_prop
    refine ⟨_,reify_mem a r g,fun z hz i hi Y hy => ?_⟩
    obtain ⟨x,rfl,l⟩ := (mem_compr r).mp hz
    exact l ⟨i,mem_pow.mp x.property _ hi⟩ hi Y (Reading.edge.mp hy)

theorem realize_support : Supports (Ic.card K) (El X) ↔
    ∃ P, Erdos1167.FO.Controls.IsPow E P X ∧ ∃ U, Internal.NormalFine E K X P U := by
  constructor
  · intro h
    obtain ⟨D,s⟩ := h.measure
    exact ⟨_,Reading.pow_iff.mpr rfl,_,reify_normal s⟩
  · rintro ⟨P,e,U,hU⟩
    rw [Reading.pow_iff] at e
    subst P
    exact (Extract.normal hU).supports

end
end Puente.Bounded

