import Certificado.Relleno
import Certificado.Diagramas

/-! The two pieces of the colour of an increasing six-tuple are
(i) all the decision diagrams and (ii) the complete relation of
coordinate equality on its triples. Both have bounded size. -/
namespace Puente.Cohen
open StdTypes Tuples
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Cod M W] [Small M W]
  {k v : Ic M}

abbrev Axes (k : Ic M) (X W : Type) [Cod M X] [Cod M W] [Small M W] :=
  Fn M (Triple W) (Fn M k.V X)

abbrev Labels (k : Ic M) (W : Type) [Cod M W] [Small M W] :=
  Fn M (Triple W) (Diagram k)

abbrev Profile (k : Ic M) :=
  Fn M Pick (Diagram k) × Fn M ((Pick × k.V) × Pick × k.V) Prop

theorem profile_size (hi : Ic.omega M ≤ k) : Ic.mk M (Profile k) ≤ k.exp.exp := by
  have v := tuple_le hi (((Ic.nat_lt_omega M 6).le.trans hi) : Ic.mk M (Fin 6) ≤ k) 3
  have j := Ic.pair_le hi v (Ic.mk_V k).le
  have h := hi.trans (Ic.lt_exp k).le
  have g := h.trans (Ic.lt_exp k.exp).le
  exact Ic.pair_le g (Ic.fn_le h (v.trans (Ic.lt_exp _).le) (diagram_size hi))
    ((Ic.fn_le hi (Ic.pair_le hi j j) (Prepare.props.trans h)).trans (Ic.lt_exp _).le)

def select (r : Fin 6 → W) (p : Pick) := r ∘ p

omit [Small M W] in
@[fun_prop] theorem select_df {B : Type} [Cod M B] {r : B → Fin 6 → W} {p : B → Pick}
    (d : Df M r) (s : Df M p) : Df M (fun x => select (r x) (p x)) :=
  Df.tuple fun _ => d.tuple_get (s.tuple_get (Df.const _))

def profile (D : Axes k X W) (L : Labels k W) (r : Fin 6 → W) : Profile k :=
  (⟨fun p => L (select r p),by fun_prop⟩,
   ⟨fun z => D (select r z.1.1) z.1.2 = D (select r z.2.1) z.2.2,by fun_prop⟩)

theorem profile_df (D : Axes k X W) (L : Labels k W) : Df M (profile D L) := by
  unfold profile; fun_prop

variable [LinearOrder W]

def Pattern (R : W → Prop) (D : Axes k X W) :=
  ∀ ⦃S f⦄, Motion R S f → ∀ ⦃t u⦄, Within S t → Within S u → ∀ i j,
    D t i = D u j ↔ D (f ∘ t) i = D (f ∘ u) j

def Uniform (R : W → Prop) (L : Labels k W) :=
  ∀ ⦃S f⦄, Motion R S f → ∀ ⦃t⦄, Within S t → L t = L (f ∘ t)

theorem read_profile {D : Axes k X W} {L : Labels k W}
    (hi : Ic.omega M < v) {e : v.V → W} (j : StrictMono e) {c : Profile k}
    (w : ∀ a : Fin 6 → v.V, StrictMono a → profile D L (e ∘ a) = c) :
    Pattern (fun x => x ∈ Set.range e) D ∧ Uniform (fun x => x ∈ Set.range e) L := by
  have := v.V_pos hi.le
  constructor
  · intro S f g t u a b i l
    obtain ⟨p,q,r,s,mp,mq,h1,h2,h3,h4⟩ := separate (Ic.later hi) j g a b
    have h := congrArg (fun z : Profile k => z.2 ((r,i),s,l)) ((w p mp).trans (w q mq).symm)
    change (D ((e ∘ p) ∘ r) i = D ((e ∘ p) ∘ s) l) =
      (D ((e ∘ q) ∘ r) i = D ((e ∘ q) ∘ s) l) at h
    rw [h1,h2,h3,h4] at h
    exact iff_of_eq h
  intro S f g t a
  obtain ⟨p,q,r,_,mp,mq,h1,_,h3,_⟩ := separate (Ic.later hi) j g a a
  have h := congrArg (fun z : Profile k => z.1 r) ((w p mp).trans (w q mq).symm)
  change L ((e ∘ p) ∘ r) = L ((e ∘ q) ∘ r) at h
  rwa [h1,h3] at h

variable [IWO M W]

theorem thin (D : Axes k X W) (L : Labels k W) (hi : Ic.omega M ≤ k)
    (s : k.exp.exp ≤ v) {R : W → Prop} (d : Df M R) (h : v.tower 5 < num M R) :
    ∃ e : v.succ.V → W, Df M e ∧ StrictMono e ∧ (∀ x, R (e x)) ∧
      Pattern (fun x => x ∈ Set.range e) D ∧ Uniform (fun x => x ∈ Set.range e) L := by
  have : Fact (Df M R) := ⟨d⟩
  rw [num_sub] at h
  have i := (((hi.trans (Ic.lt_exp _).le).trans (Ic.lt_exp _).le).trans s)
  have g : Df M (fun x : Fin 6 → {w // R w} => profile D L (Subtype.val ∘ x)) :=
    (profile_df D L).comp (Df.id.postcompose (by fun_prop))
  obtain ⟨p,c,m,r,w⟩ := ER.general 5 i ((profile_size hi).trans s) h g
  let e (x) := (p x).val
  have j : StrictMono e := fun _ _ l => r l
  exact ⟨e,by unfold e; fun_prop,j,fun x => (p x).property,
    read_profile (i.trans_lt (Ic.lt_succ _)) j (c := c) w⟩

end
end Puente.Cohen
