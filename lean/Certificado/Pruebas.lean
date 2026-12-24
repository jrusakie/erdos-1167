import Certificado.Traza

/-!
The two tests of §3.3. Some triples may have several valid witnesses.
Only existence and correctness of a coded selection are used.
-/
namespace Puente.Walk
open StdTypes Set Puente.Partition Puente.Transversal
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {k t : Ic M} {q : Values k} {E : t.cf.V → k.cf.V → k.cf.V → Prop}

def Test (q : Values k) (E : t.cf.V → k.cf.V → k.cf.V → Prop)
    (x y z : k.succ.V) (p : Bool × t.cf.V) :=
  (p.1 = false ∧ E p.2 (q x y) (q x z)) ∨ (p.1 = true ∧ E p.2 (q x z) (q y z))

def Quiet (q : Values k) (E : t.cf.V → k.cf.V → k.cf.V → Prop) (X : Set k.succ.V) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z →
    ∀ i, ¬ E i (q x y) (q x z) ∧ ¬ E i (q x z) (q y z)

theorem tests (hi : Ic.omega M ≤ k) (ti : Ic.omega M ≤ t)
    (h : Guide k q) (e : Net t k.cf E)
    (a : Γ) (big : t.cf ≤ Ic.mk M Γ) :
    ∃ f : Finset k.succ.V → Γ, Df M f ∧ ∀ (c : Γ) (X : Set k.succ.V),
      Df M (fun x => x ∈ X) → Ic.nat M 4 ≤ countIn M X →
      Dlt.Hom 3 X (fun s => f s = c) → c = a ∧ Quiet q E X := by
  have dq := h.df
  have de := e.df
  have gi := (Ic.cf_inf ti).trans big
  obtain ⟨j,dj,ij,na⟩ := avoid a gi (Ic.pair_le gi
    ((finite_lt (Γ := Bool)).le.trans gi) ((Ic.mk_V _).trans_le big))
  have := k.succ.V_pos (hi.trans k.lt_succ.le)
  let R (z : k.succ.V × k.succ.V × k.succ.V) (c : Γ) :=
    (c = a ∧ ∀ p, ¬ Test q E z.1 z.2.1 z.2.2 p) ∨ ∃ p, Test q E z.1 z.2.1 z.2.2 p ∧ j p = c
  obtain ⟨g,dg,hg⟩ := choice (M := M) (R := R) (by unfold R Test; fun_prop) (by
    intro z
    by_cases ex : ∃ p, Test q E z.1 z.2.1 z.2.2 p
    · obtain ⟨p,hp⟩ := ex
      exact ⟨j p,.inr ⟨p,hp,rfl⟩⟩
    · exact ⟨a,.inl ⟨rfl,not_exists.mp ex⟩⟩)
  obtain ⟨f,df,hf⟩ := col3 (g := fun x y z => g (x,y,z)) dg
  refine ⟨f,df,?_⟩
  intro c X dx size hom
  have holds (x y z : k.succ.V) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (xy : x < y) (yz : y < z) :
      R (x,y,z) c := by
    have eq := (hf _ _ _ xy yz).symm.trans (hom3_iff.mp hom _ hx _ hy _ hz xy yz)
    exact eq ▸ hg (x,y,z)
  by_cases ca : c = a
  · subst c
    refine ⟨rfl,?_⟩
    intro x hx y hy z hz xy yz i
    rcases holds _ _ _ hx hy hz xy yz with ⟨_,u⟩|⟨p,_,u⟩
    · exact ⟨fun l => u (false,i) (.inl ⟨rfl,l⟩),fun l => u (true,i) (.inr ⟨rfl,l⟩)⟩
    · exact (na _ u).elim
  obtain ⟨x,m,hx⟩ := few dx size
  have label (u v w : Fin 4) (uv : u < v) (vw : v < w) :
      ∃ p, Test q E (x u) (x v) (x w) p ∧ j p = c :=
    (holds _ _ _ (hx u) (hx v) (hx w) (m uv) (m vw)).resolve_left (fun h => ca h.1)
  obtain ⟨p,_,ep⟩ := label 0 1 2 (by decide) (by decide)
  have every (u v w : Fin 4) (uv : u < v) (vw : v < w) : Test q E (x u) (x v) (x w) p := by
    obtain ⟨p',h,e⟩ := label u v w uv vw
    exact (ij (e.trans ep.symm)) ▸ h
  have h₀ := every 0 1 2 (by decide) (by decide)
  have h₁ := every 0 1 3 (by decide) (by decide)
  have h₂ := every 0 2 3 (by decide) (by decide)
  have h₃ := every 1 2 3 (by decide) (by decide)
  obtain ⟨b,i⟩ := p
  cases b <;> simp [Test] at h₀ h₁ h₂ h₃
  · exact (e.tri _ _ _ _ h₀ h₁ h₂).elim
  · exact (e.tri _ _ _ _ h₁ h₂ h₃).elim

end
end Puente.Walk
