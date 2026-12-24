import Certificado.RadoGeneral

/-! From homogeneity on increasing six-tuples to invariance on
arbitrary pairs of triples, including coincidences and repetitions. -/
namespace Puente.Cohen
noncomputable section
variable {W B : Type} [LinearOrder W] [LinearOrder B]
  {m n : ℕ}

theorem pad [Nonempty B] (l : ∀ b : B, ∃ c, b < c) (h : n ≤ m)
    {t : Fin n → B} (d : StrictMono t) :
    ∃ b : Fin m → B, StrictMono b ∧ ∀ i, b (Fin.castLE h i) = t i := by
  induction h with
  | refl => exact ⟨t,d,fun _ => rfl⟩
  | @step i h0 ih =>
    obtain ⟨c,u,v⟩ := ih
    obtain ⟨x,hx⟩ := (Set.finite_range c).bddAbove
    obtain ⟨y,hy⟩ := l x
    refine ⟨Fin.snoc c y,?_,?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun j => ?_) b
      · intro w
        obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt w)
        rw [Fin.snoc_castSucc,Fin.snoc_last]
        exact (hx ⟨j,rfl⟩).trans_lt hy
      intro w
      obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (w.trans (Fin.castSucc_lt_last _)))
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact u (Fin.castSucc_lt_castSucc_iff.mp w)
    intro j
    change (Fin.snoc c y : Fin (i+1) → B) (Fin.castLE h0 j).castSucc = t j
    rw [Fin.snoc_castSucc,v]

theorem align [Nonempty B] (l : ∀ b : B, ∃ c, b < c) {e : B → W} (j : StrictMono e)
    {s : Finset W} (h : s.card ≤ n) {f : W → W}
    (a : ∀ x ∈ s, x ∈ Set.range e) (b : ∀ x ∈ s, f x ∈ Set.range e)
    (u : StrictMonoOn f s) :
    ∃ p q : Fin n → B, StrictMono p ∧ StrictMono q ∧
      ∀ x ∈ s, ∃ i, e (p i) = x ∧ e (q i) = f x := by
  let c := s.orderEmbOfFin rfl
  have hc : ∀ i, c i ∈ s := s.orderEmbOfFin_mem rfl
  choose r hr using fun i => a _ (hc i)
  choose t ht using fun i => b _ (hc i)
  have mr : StrictMono r := by
    intro x y g
    rw [← j.lt_iff_lt,hr,hr]
    exact c.strictMono g
  have mt : StrictMono t := by
    intro x y g
    rw [← j.lt_iff_lt,ht,ht]
    exact u (hc _) (hc _) (c.strictMono g)
  obtain ⟨p,mp,hp⟩ := pad l h mr
  obtain ⟨q,mq,hq⟩ := pad l h mt
  refine ⟨p,q,mp,mq,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ : x ∈ Set.range c := (s.range_orderEmbOfFin rfl).symm ▸
    (show x ∈ (s : Set W) from hx)
  exact ⟨_,(congrArg e (hp i)).trans (hr i),(congrArg e (hq i)).trans (ht i)⟩

abbrev Triple (W : Type) := Fin 3 → W
abbrev Pick := Triple (Fin 6)

def Within {A : Type} (R : A → Prop) (t : Triple A) := ∀ i, R (t i)

structure Motion (R S : W → Prop) (f : W → W) : Prop where
  src : ∀ x, S x → R x
  dst : ∀ x, S x → R (f x)
  mono : StrictMonoOn f {x | S x}

theorem separate [Nonempty B] (l : ∀ b : B, ∃ c, b < c) {e : B → W} (j : StrictMono e)
    {S : W → Prop} {f : W → W} (a : Motion (fun x => x ∈ Set.range e) S f)
    {t u : Triple W} (v : Within S t) (w : Within S u) :
    ∃ (p q : Fin 6 → B) (r s : Pick), StrictMono p ∧ StrictMono q ∧
      (e ∘ p) ∘ r = t ∧ (e ∘ p) ∘ s = u ∧
      (e ∘ q) ∘ r = f ∘ t ∧ (e ∘ q) ∘ s = f ∘ u := by
  classical
  let Z := Finset.univ.image t ∪ Finset.univ.image u
  have z : Z.card ≤ 6 := (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp))
  have sub (x) (hx : x ∈ Z) : S x := by
    rcases Finset.mem_union.mp hx with g|g
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp g; exact v i
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp g; exact w i
  obtain ⟨p,q,mp,mq,r⟩ := align l j z (f := f) (fun x h => a.src x (sub _ h))
    (fun x h => a.dst x (sub _ h)) (a.mono.mono (fun _ h => sub _ h))
  choose b hb hb' using fun i => r (t i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  choose c hc hc' using fun i => r (u i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  exact ⟨p,q,b,c,mp,mq,funext hb,funext hc,funext hb',funext hc'⟩

end
end Puente.Cohen
