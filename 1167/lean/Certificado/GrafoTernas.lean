import Certificado.GrafoPares
import Certificado.TernasMag

/-! Pull back an arbitrary internal graph on triples. Its values away
from the layer of size three need not encode a function. -/
namespace Puente.Reading
open StdTypes Erdos1167.FO.Controls
open scoped Classical
noncomputable section

variable {M X : Type} [SetModel M] [Cod M X] [Small M X] [LinearOrder X]
  {D F : M} {f : X → El D}
local notation "E" => (SetModel.E (M := M))

def triple (f : X → El D) (x y z : X) : El (pow D) :=
  ⟨members M {f x,f y,f z},mem_pow.mpr (members_sub _)⟩

omit [Small M X] [LinearOrder X] in
theorem triple_df (df : Df M f) :
    Df M (fun t : X × X × X => triple f t.1 t.2.1 t.2.2) := by
  unfold triple
  apply Df.subMk
  unfold members
  apply Df.compr
  simp only [Finset.mem_insert,Finset.mem_singleton]
  fun_prop

omit [Cod M X] [Small M X] [LinearOrder X] in
theorem symmetric (f : X → El D) (c : El (pow D) → Om M) :
    Symmetric3 (fun x y z => c (triple f x y z)) := by
  constructor <;> intro x y z <;> apply congrArg c <;> apply Subtype.ext <;>
    apply members_injective.mpr <;> ext <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem read_layer (h : Colouring E F D (numeral M 3).val (omega M)) :
    ∃ c : El (pow D) → Om M, Df M c ∧
      ∀ s, Size E (numeral M 3).val s.val → Edge E F s.val (c s).val := by
  let R (s : El (pow D)) (i : Om M) := Size E (numeral M 3).val s.val → Edge E F s.val i.val
  refine choice (R := R) (by unfold R; fun_prop) fun s => ?_
  by_cases k : Size E (numeral M 3).val s.val
  · obtain ⟨i,hi,e⟩ := h _ ⟨mem_pow.mp s.property,k⟩
    exact ⟨⟨i,hi⟩,fun _ => (e i).mpr rfl⟩
  · exact ⟨Om.zero,fun h => (k h).elim⟩

omit [Cod M X] [Small M X] in
theorem pull {c : El (pow D) → Om M}
    (hc : ∀ s, Size E (numeral M 3).val s.val → Edge E F s.val (c s).val)
    {p : X → Prop} {Y : M} {i : Om M}
    (cov : ∀ a, a ε Y → ∃ x, p x ∧ (f x).val = a)
    (mono : ∀ x y z, p x → p y → p z → x < y → y < z → c (triple f x y z) = i) :
    Homog E F Y (numeral M 3).val i.val := by
  rintro s ⟨sub,hs⟩
  obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,rfl⟩ :=
    triple_list (f := f) (p := p) (fun a ha => cov a (sub _ ha)) hs
  rw [← mono x y z hx hy hz hxy hyz]
  exact hc (triple f x y z) hs

omit [Cod M X] [Small M X] in
theorem four_choices {B : Type} {g : X → X → X → B} {i : B} {x y z u : X}
    (xy : x < y) (yz : y < z) (zu : z < u)
    (a : g x y z = i) (b : g x y u = i) (c : g x z u = i) (d : g y z u = i) :
    ∀ r s t, r ∈ ({x,y,z,u} : Finset X) → s ∈ ({x,y,z,u} : Finset X) →
      t ∈ ({x,y,z,u} : Finset X) → r < s → s < t → g r s t = i := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  grind

end
end Puente.Reading
