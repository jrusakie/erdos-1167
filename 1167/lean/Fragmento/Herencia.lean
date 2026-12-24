import Fragmento.Cierre

/-!
The internal H(θ⁺) has size at most 2^θ. A code is just the
membership diagram of a surjective enumeration, with repetitions
allowed. Uniqueness only needs induction on a definable predicate.
No external Mostowski collapse or standard ω is assumed.
-/
namespace Puente.Bounded.Hereditary
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {θ : Ic M} {x y T U : M}

abbrev Diagram (θ : Ic M) := Fn M (θ.V × θ.V) Prop

def Lists (T : M) (f : Fn M θ.V M) (r : Diagram θ) : Prop :=
  TransSet T ∧ (∀ x, x ε T ↔ ∃ i, f i = x) ∧ (∀ i j, r (i,j) ↔ f i ε f j)

def Code (r : Diagram θ) (T : M) := ∃ f, Lists T f r

@[fun_prop] theorem trans_df {v : A → M} (dv : Df M v) :
    Df M (fun a => TransSet (v a)) := by unfold TransSet; fun_prop

@[fun_prop] theorem code_df {r : A → Diagram θ} {T : A → M} (d : Df M r) (e : Df M T) :
    Df M (fun a => Code (r a) (T a)) := by unfold Code Lists; fun_prop

theorem member {r : Diagram θ} {f : Fn M θ.V M} (h : Lists T f r) (i : θ.V) :
    f i ε T := (h.2.1 _).mpr ⟨i,rfl⟩

theorem same {r : Diagram θ} {f g : Fn M θ.V M} (a : Lists T f r) (b : Lists U g r) :
    ∀ i, f i = g i := by
  have v : ∀ x, ∀ i, f i = x → f i = g i := by
    refine mem_ind (p := fun x => ∀ i, f i = x → f i = g i) (by fun_prop) ?_
    rintro x ih i rfl
    refine set_ext fun y => ?_
    constructor
    · intro hy
      obtain ⟨j,rfl⟩ := (a.2.1 y).mp (a.1 (member a i) hy)
      rw [ih _ hy j rfl]
      exact (b.2.2 _ _).mp ((a.2.2 _ _).mpr hy)
    · intro hy
      obtain ⟨j,rfl⟩ := (b.2.1 y).mp (b.1 (member b i) hy)
      have e := (a.2.2 _ _).mp ((b.2.2 _ _).mpr hy)
      rwa [← ih _ e j rfl]
  exact fun i => v _ i rfl

theorem unique {r : Diagram θ} (h : Code r T) (u : Code r U) : T = U := by
  obtain ⟨f,a⟩ := h
  obtain ⟨g,b⟩ := u
  have e := Fn.ext' (same a b)
  subst g
  exact set_ext fun x => (a.2.1 x).trans (b.2.1 x).symm

def Witnessed (θ : Ic M) (T : M) := TransSet T ∧ Ic.card T ≤ θ

theorem diagram (g : Witnessed θ T) (hx : x ε T) : ∃ r : Diagram θ, Code r T := by
  have e := Ic.mk_le.mp ((Ic.mk_el T).trans_le (g.2.trans_eq (Ic.mk_V _).symm))
  let _ : Nonempty (El T) := ⟨⟨x,hx⟩⟩
  obtain ⟨f,d,h⟩ := e.surj
  let z : Fn M θ.V M := ⟨fun i => (f i).val,by fun_prop⟩
  refine ⟨⟨fun p => z p.1 ε z p.2,by fun_prop⟩,z,g.1,fun y => ?_,fun _ _ => Iff.rfl⟩
  constructor
  · intro l
    obtain ⟨i,hf⟩ := h ⟨y,l⟩
    exact ⟨i,congrArg Subtype.val hf⟩
  · rintro ⟨i,rfl⟩
    exact (f i).property

def Model (θ : Ic M) (Y : M) := ∀ x, x ε Y ↔ ∃ T, Witnessed θ T ∧ x ε T

theorem exists_model (hi : Ic.omega M ≤ θ) : ∃ Y : M, Model θ Y ∧ Ic.card Y ≤ θ.exp := by
  let R (r : Diagram θ) (X : M) := Witnessed θ X ∧ Code r X
  have d : Df M (fun p : Diagram θ × M => R p.1 p.2) := by unfold R Witnessed; fun_prop
  have dr : Df M (fun r : Diagram θ => ∃ T, R r T) := Df.ex d
  obtain ⟨f,df,hf⟩ := choice (M := M) (R := fun r X =>
    ((∃ T, R r T) → R r X) ∧ ((¬ ∃ T, R r T) → X = emp)) (by fun_prop) fun r => by
      by_cases h : ∃ T, R r T
      · obtain ⟨T,e⟩ := h
        exact ⟨T,fun _ => e,fun n => (n ⟨_,e⟩).elim⟩
      exact ⟨emp,fun g => (h g).elim,fun _ => rfl⟩
  have sm : ∀ r, Witnessed θ (f r) := by
    intro r
    by_cases h : ∃ T, R r T
    · exact ((hf r).1 h).1
    rw [(hf r).2 h]
    exact ⟨fun a => (not_mem_emp _ a).elim,(Ic.card_emp hi).le⟩
  obtain ⟨Y,hy⟩ := iUnion_ex df
  refine ⟨Y,fun x => ?_,?_⟩
  · rw [hy]
    constructor
    · exact fun ⟨r,h⟩ => ⟨_,sm r,h⟩
    · rintro ⟨T,g,hx⟩
      obtain ⟨r,e⟩ := diagram g hx
      exact ⟨r,by rwa [unique ((hf r).1 ⟨T,g,e⟩).2 e]⟩
  · have l : Ic.mk M (Diagram θ) ≤ θ.exp := by
      rw [← Ic.exp_mk]
      exact Ic.exp_mono (Ic.pair_le hi (Ic.mk_V _).le (Ic.mk_V _).le)
    have m := (Ic.lt_exp θ).le
    refine Ic.covered (hi.trans m) (p := fun _ => True) (by fun_prop) df
      (num_all.trans_le l) (fun r _ => (sm r).2.trans m) ?_
    intro x hx
    obtain ⟨r,e⟩ := (hy x).mp hx
    exact ⟨r,trivial,e⟩



variable {Y : M}

theorem singleton (x : M) : Ic.card (sng x) ≤ Ic.omega M := by
  refine Ic.card_le.mpr ⟨fun _ => Om.zero,by fun_prop,fun a b _ => Subtype.ext ?_⟩
  exact (mem_sng.mp a.property).trans (mem_sng.mp b.property).symm

theorem Model.trans (h : Model θ Y) : TransSet Y := by
  intro x y he hy
  obtain ⟨T,g,t⟩ := (h x).mp he
  exact (h y).mpr ⟨T,g,g.1 t hy⟩

theorem Model.size (h : Model θ Y) (e : x ε Y) : Ic.card x ≤ θ := by
  obtain ⟨T,g,t⟩ := (h x).mp e
  exact (show incl x T from fun _ z => g.1 t z).card.trans g.2

theorem Model.close (h : Model θ Y) (hi : Ic.omega M ≤ θ)
    (e : incl x Y) (l : Ic.card x ≤ θ) : x ε Y := by
  obtain ⟨f,df,hf⟩ := choice (M := M) (R := fun i : El x => fun T =>
    Witnessed θ T ∧ i.val ε T) (by unfold Witnessed; fun_prop)
      fun i => (h i.val).mp (e _ i.property)
  obtain ⟨V,hV⟩ := iUnion_ex df
  have v : Ic.card V ≤ θ := Ic.covered hi (p := fun _ => True) (by fun_prop) df
    (num_all.trans_le ((Ic.mk_el _).trans_le l)) (fun i _ => (hf i).1.2) fun a ha => by
      obtain ⟨i,u⟩ := (hV _).mp ha
      exact ⟨i,trivial,u⟩
  refine (h x).mpr ⟨un V (sng x),⟨?_,Ic.card_un hi v ((singleton _).trans hi)⟩,
    mem_un.mpr (.inr (mem_sng.mpr rfl))⟩
  intro a b ha hb
  refine mem_un.mpr (.inl ((hV b).mpr ?_))
  rcases mem_un.mp ha with u|u
  · obtain ⟨i,r⟩ := (hV a).mp u
    exact ⟨i,(hf i).1.1 r hb⟩
  · rw [mem_sng] at u
    subst a
    exact ⟨⟨b,hb⟩,(hf ⟨b,hb⟩).2⟩

theorem Model.sub (h : Model θ Y) (hi : Ic.omega M ≤ θ)
    (e : y ε Y) (l : incl x y) : x ε Y :=
  h.close hi (fun _ z => h.trans e (l _ z)) (l.card.trans (h.size e))

theorem Model.pair (h : Model θ Y) (hi : Ic.omega M ≤ θ)
    (e : x ε Y) (l : y ε Y) : upair x y ε Y := by
  have u : upair x y = un (sng x) (sng y) := by
    refine set_ext fun z => ?_
    rw [mem_upair,mem_un,mem_sng,mem_sng]
  refine h.close hi (fun z hz => ?_) (by
    rw [u]
    exact Ic.card_un hi ((singleton _).trans hi) ((singleton _).trans hi))
  rcases mem_upair.mp hz with rfl|rfl
  · exact e
  · exact l

theorem Model.join (h : Model θ Y) (hi : Ic.omega M ≤ θ)
    (e : x ε Y) (l : y ε Y) : un x y ε Y :=
  h.close hi (fun _ hz => (mem_un.mp hz).elim (fun a => h.trans e a) (fun a => h.trans l a))
    (Ic.card_un hi (h.size e) (h.size l))

theorem Model.powers (h : Model θ Y) (hi : Ic.omega M ≤ θ)
    (e : x ε Y) (l : Ic.card (pow x) ≤ θ) : pow x ε Y :=
  h.close hi (fun _ hz => h.sub hi e (mem_pow.mp hz)) l

theorem Model.ordinal (h : Model θ Y) (hi : Ic.omega M ≤ θ) {i : Ic M} (l : i ≤ θ) :
    i.set ε Y := by
  have a := (Ic.card_set i).trans_le l
  exact h.close hi (fun _ e => (h _).mpr ⟨i.set,⟨fun x y => i.on.1 _ x _ y,a⟩,e⟩) a

end
end Puente.Bounded.Hereditary

