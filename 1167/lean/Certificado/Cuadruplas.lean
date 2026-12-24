import Certificado.Segmentos
import Certificado.Pivote

/-!
The four-point comparison colouring at a singular cardinal.
The overlap proof has two parts. An increase must persist along a
tail. If there is no increase then minimization yields a constant tail.
-/
namespace Puente.Partition
open StdTypes Dlt Set Erdos1167.SS
noncomputable section
variable {M W J Γ : Type} [SetModel M] [Founded M] [Cod M W] [Small M W]
   [LinearOrder W] [IWO M W] [Cod M J] [Small M J] [LinearOrder J] [IWO M J]
   [Cod M Γ] {l : Ic M} {k : Γ → Ic M}

theorem immediate (hi : Ic.omega M ≤ l) :
    ∃ S : l.V → l.V, Df M S ∧ ∀ x, x < S x ∧ ∀ y, x < y → S x ≤ y :=
  choice (M := M) (R := fun x y => x < y ∧ ∀ z, x < z → y ≤ z)
    (by fun_prop) fun x => IWO.min (M := M) (p := fun y => x < y) (by fun_prop) (Ic.V_gt hi x)

omit [IWO M W] in
theorem increase (hi : Ic.omega M ≤ l) (sm : Ic.mk M J < l)
    {c : W → W → J} (dc : Df M (fun z : W × W => c z.1 z.2)) (wide : Wide M l c)
    {e : l.V → W} (de : Df M e) (me : StrictMono e)
    (h : ∀ x y z t, x < y → y < z → z < t → c (e x) (e y) < c (e y) (e z) →
      c (e y) (e z) < c (e z) (e t)) : False := by
  by_cases up : ∃ x y z, x < y ∧ y < z ∧ c (e x) (e y) < c (e y) (e z)
  · obtain ⟨x,y,z,xy,yz,u⟩ := up
    have tail (a b d : l.V) (za : z < a) (ab : a < b) (bd : b < d) :
        c (e a) (e b) < c (e b) (e d) :=
      h z a b d za ab bd (h y z a b yz za ab (h x y z a xy yz za u))
    obtain ⟨S,dS,hS⟩ := immediate hi
    let g (a : l.V) := c (e a) (e (S a))
    have dg : Df M g := by unfold g; fun_prop
    have lt (a b : l.V) (za : z < a) (ab : a < b) : g a < g b := by
      rcases ((hS a).2 b ab).eq_or_lt with rfl|l
      · exact tail _ _ _ za (hS a).1 (hS _).1
      · exact (tail _ _ _ za (hS a).1 l).trans (tail _ _ _ (za.trans (hS a).1) l (hS b).1)
    refine (not_le.mpr sm) ((Ic.V_tail hi z).ge.trans (bound_num (by fun_prop) dg ?_))
    intro a za b zb eq
    exact le_antisymm (le_of_not_gt (fun ba => (lt b a zb ba).ne eq.symm))
      (le_of_not_gt (fun ab => (lt a b za ab).ne eq))
  · push Not at up
    obtain ⟨x⟩ := l.V_pos hi
    obtain ⟨y,xy⟩ := Ic.V_gt hi x
    obtain ⟨_,⟨a,b,ab,rfl⟩,lo⟩ := IWO.min (M := M)
      (p := fun j => ∃ a b, a < b ∧ c (e a) (e b) = j) (by fun_prop) ⟨_,x,y,xy,rfl⟩
    exact wide.tail hi de me b (c (e a) (e b)) fun p q bp pq =>
      le_antisymm ((up b p q bp pq).trans (up a b p ab bp)) (lo _ ⟨p,q,pq,rfl⟩)

theorem quad [Nonempty W] (hi : Ic.omega M ≤ l) (sm : Ic.mk M J < l)
    {c : W → W → J} (dc : Df M (fun z : W × W => c z.1 z.2)) (wide : Wide M l c)
    (a b : Γ) (ab : a ≠ b) (ha : l ≤ k a) (low : ∀ i, Ic.nat M 5 ≤ k i) :
    ∃ f : Finset W → Γ, Bad k 4 f := by
  let g (x y z t : W) := if c x y < c y z ∧ c z t ≤ c y z then b else a
  obtain ⟨f,df,hf⟩ := col4 (M := M) (g := g) (by unfold g; fun_prop)
  refine ⟨f,df,?_⟩
  intro i X dx big hom
  have eq (x y z t : W) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (ht : t ∈ X)
      (xy : x < y) (yz : y < z) (zt : z < t) : g x y z t = i :=
    (hf x y z t xy yz zt).symm.trans (hom4 hom hx hy hz ht xy yz zt)
  by_cases e : i = a
  · subst i
    obtain ⟨j,dj,m,hj⟩ := IWO.inside dx (ha.trans big)
    refine increase hi sm dc wide dj m ?_
    intro x y z t xy yz zt up
    by_contra! down
    have l := eq _ _ _ _ (hj x) (hj y) (hj z) (hj t) (m xy) (m yz) (m zt)
    exact ab (by simpa [g,up,down] using l.symm)
  · obtain ⟨x,m,hx⟩ := few dx ((low i).trans big)
    have l := eq _ _ _ _ (hx 0) (hx 1) (hx 2) (hx 3) (m (by decide)) (m (by decide)) (m (by decide))
    have r := eq _ _ _ _ (hx 1) (hx 2) (hx 3) (hx 4) (m (by decide)) (m (by decide)) (m (by decide))
    unfold g at l r
    split_ifs at l r with p q
    · exact (not_lt.mpr p.2) q.1
    · exact e r.symm
    · exact e l.symm
    · exact e l.symm

theorem k7 [Nontrivial Γ] (ch : CHolds M) (sing : l.Singular) (a : Γ) (ha : l ≤ k a)
    (low : ∀ i, Ic.nat M 4 ≤ k i) : Fails l.exp 4 (Next k) := by
  rw [ch l sing.inf]
  have := l.succ.V_pos (sing.inf.trans l.lt_succ.le)
  obtain ⟨b,ne⟩ := exists_ne a
  obtain ⟨c,dc,hc⟩ := wide sing
  exact quad sing.inf ((Ic.mk_V _).trans_lt sing.lt) dc hc a b ne.symm
    (ha.trans (Ic.le_plus _)) (fun i => (Ic.plus_nat (M := M) (n := 4)).ge.trans (Ic.plus_mono (low i)))

end
end Puente.Partition
