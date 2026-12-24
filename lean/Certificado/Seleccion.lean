import Certificado.Pruebas

/-!
Choose τ points in a putative large zero-homogeneous set. A cofinal
sequence in its copy of κ supplies the columns for all tests.
-/
namespace Puente.Walk
open StdTypes Set Puente.Transversal
noncomputable section
variable {M : Type} [SetModel M] [Founded M] {k t : Ic M}
  {q : Values k} {E : t.cf.V → k.cf.V → k.cf.V → Prop}
  {X : Set k.succ.V} {e : k.V → k.succ.V} {J : k.cf.V → k.succ.V}
  {r : k.V → k.cf.V}

theorem Quiet.bounds (net : Net t k.cf E) (g : Guide k q) (hi : Ic.omega M ≤ k)
    (lt : t < k.cf) (dx : Df M (fun x => x ∈ X)) (h : Quiet q E X)
    (de : Df M e) (mem : ∀ i, e i ∈ X) :
    ∃ r : k.V → k.cf.V, Df M r ∧ ∀ x z, z ∈ X → e x < z → q (e x) z < r x := by
  have dq := g.df
  refine choice (M := M) (R := fun x b => ∀ z, z ∈ X → e x < z → q (e x) z < b)
    (by fun_prop) ?_
  intro x
  let p (i : k.cf.V) := ∃ z, z ∈ X ∧ e x < z ∧ q (e x) z = i
  have dp : Df M p := by unfold p; fun_prop
  obtain ⟨b,hb⟩ := net.bounded (Ic.cf_inf hi) (Ic.regular_cf hi) lt.le dp (by
    rintro _ ⟨y,hy,xy,rfl⟩ _ ⟨z,hz,xz,rfl⟩ i
    rcases lt_trichotomy y z with yz|rfl|zy
    · exact (h _ (mem x) _ hy _ hz xy yz i).1
    · exact net.irr _ _
    · exact fun a => (h _ (mem x) _ hz _ hy xz zy i).1 (net.symm _ _ _ a))
  exact ⟨b,fun z hz xz => hb _ ⟨z,hz,xz,rfl⟩⟩

theorem Guide.high (g : Guide k q) (hi : Ic.omega M ≤ k) (de : Df M e)
    (me : StrictMono e) (dJ : Df M J) (b : k.V) (a : k.cf.V) :
    ∃ x, b < x ∧ ∀ j, e x < J j → a < q (e x) (J j) := by
  have dq := g.df
  obtain ⟨v,cv,vt,bound⟩ := g.small a
  by_contra! h
  have small : num M (fun x => b < x) ≤ v := by
    refine num_cover ((Ic.cf_inf hi).trans cv) (p := fun _ : k.cf.V => True) (by fun_prop)
      (by fun_prop) (R := fun j x => e x < J j ∧ q (e x) (J j) ≤ a)
      (by fun_prop) ((num_all.trans (Ic.mk_V _)).trans_le cv) ?_ ?_
    · intro j _
      exact (num_inj (by fun_prop) (by fun_prop) de (fun _ hx => hx)
        (fun _ _ _ _ eq => me.injective eq)).trans (bound _)
    · intro x l
      obtain ⟨j,hj⟩ := h x l
      exact ⟨j,trivial,hj⟩
  exact (not_le.mpr vt) ((Ic.V_tail hi b).ge.trans small)

theorem Guide.separate (g : Guide k q) (hi : Ic.omega M ≤ k) (lt : t < k.cf)
    (de : Df M e) (me : StrictMono e) (dJ : Df M J) (dr : Df M r) :
    ∃ f : t.V → k.V, Df M f ∧ StrictMono f ∧
      ∀ i j, i < j → ∀ u, e (f j) < J u → r (f i) < q (e (f j)) (J u) := by
  let R (j : t.V) (p : Fn M t.V k.V) (y : k.V) :=
    ∀ i, i < j → p i < y ∧ ∀ u, e y < J u → r (p i) < q (e y) (J u)
  have dq := g.df
  have step (j : t.V) (p : Fn M t.V k.V) : ∃ y, R j p y := by
    obtain ⟨b,hb⟩ := Ic.cf_bdd_map ((Ic.mk_V _).trans_lt lt) p.df
    obtain ⟨a,ha⟩ := (Ic.regular_cf hi).bdd_map ((Ic.mk_V _).trans_lt lt)
      (f := fun i => r (p i)) (by fun_prop)
    obtain ⟨y,l,h⟩ := g.high hi de me dJ b a
    exact ⟨y,fun i _ => ⟨(hb i).trans l,fun u uy => (ha i).trans (h u uy)⟩⟩
  obtain ⟨f,h⟩ := IWO.choices (k.V_pos hi).some (Q := fun _ _ => True) (R := R)
    (by fun_prop) (by unfold R; fun_prop)
    (fun j p w eq y hy i ij => by rw [← eq i ij]; exact hy i ij)
    (fun j p _ => (step j p).imp fun _ h => ⟨trivial,h⟩)
  exact ⟨_,f.df,fun i j l => ((h j).2 _ l).1,fun i j l => ((h j).2 _ l).2⟩

end
end Puente.Walk
