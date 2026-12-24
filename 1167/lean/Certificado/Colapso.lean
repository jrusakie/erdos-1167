import Certificado.Inaccesible

/-!
Collapse a trace by recursion on the internal membership relation. No
assumption of external well-foundedness. The partial graphs can be
combined since their consistency follows by internal induction.
-/
namespace Puente
noncomputable section
namespace Trace

variable {M A : Type} [SetModel M] [Cod M A]

def Step (s p x y : M) : Prop :=
  (∀ a, a ε x → a ε s → ∃ b, b ε y ∧ pr a b ε p) ∧
  ∀ b, b ε y → ∃ a, a ε x ∧ a ε s ∧ pr a b ε p

def Good (s p : M) : Prop := ∀ t, t ε p → ∃ x y, t = pr x y ∧ Step s p x y

def At (s x y : M) : Prop := ∃ p, Good s p ∧ pr x y ε p

@[fun_prop] theorem ds {s p x y : A → M} (hs : Df M s) (hp : Df M p)
    (hx : Df M x) (hy : Df M y) : Df M (fun a => Step (s a) (p a) (x a) (y a)) := by
  unfold Step
  fun_prop

@[fun_prop] theorem dg {s p : A → M} (hs : Df M s) (hp : Df M p) :
    Df M (fun a => Good (s a) (p a)) := by unfold Good; fun_prop

@[fun_prop] theorem da {s x y : A → M} (hs : Df M s) (hx : Df M x) (hy : Df M y) :
    Df M (fun a => At (s a) (x a) (y a)) := by unfold At; fun_prop

variable {s p q x y z : M}

theorem Good.step (g : Good s p) (e : pr x y ε p) : Step s p x y := by
  obtain ⟨u,v,h,h'⟩ := g _ e
  obtain ⟨rfl,rfl⟩ := pr_inj.mp h
  exact h'

theorem unique (s x : M) : ∀ y z, At s x y → At s x z → y = z := by
  refine mem_ind (p := fun x => ∀ y z, At s x y → At s x z → y = z) (by fun_prop) ?_ x
  rintro a ih y z ⟨p,hp,e⟩ ⟨q,hq,f⟩
  apply set_ext
  intro b
  constructor
  · intro l
    obtain ⟨i,hi,t,g⟩ := (hp.step e).2 _ l
    obtain ⟨c,hc,g'⟩ := (hq.step f).1 i hi t
    rwa [ih i hi b c ⟨p,hp,g⟩ ⟨q,hq,g'⟩]
  · intro l
    obtain ⟨i,hi,t,g⟩ := (hq.step f).2 _ l
    obtain ⟨c,hc,g'⟩ := (hp.step e).1 i hi t
    rwa [ih i hi b c ⟨q,hq,g⟩ ⟨p,hp,g'⟩]

theorem Step.mono (h : Step s p x y) (sub : ∀ t, t ε p → t ε q) : Step s q x y := by
  constructor
  · intro i hi l
    obtain ⟨c,hc,g⟩ := h.1 i hi l
    exact ⟨c,hc,sub _ g⟩
  · intro b hb
    obtain ⟨i,hi,l,g⟩ := h.2 _ hb
    exact ⟨i,hi,l,sub _ g⟩

theorem total (s x : M) : ∃ y, At s x y := by
  refine mem_ind (p := fun x => ∃ y, At s x y) (by fun_prop) ?_ x
  intro a ih
  obtain ⟨f,df,hf⟩ := choice (M := M)
    (R := fun i : El a => fun y : M × M => Good s y.2 ∧ pr i.val y.1 ε y.2)
    (by fun_prop) (fun i => by
      obtain ⟨b,t,ht,hb⟩ := ih _ i.property
      exact ⟨(b,t),ht,hb⟩)
  let b : M := slice (fun i : El a => i.val ε s) (fun i => (f i).1)
  obtain ⟨q,hq⟩ := iUnion_ex df.snd
  let r := un q (sng (pr a b))
  have sub (i : El a) (t : M) (e : t ε (f i).2) : t ε r :=
    mem_un.mpr (.inl ((hq _).mpr ⟨i,e⟩))
  have avail (i : El a) : pr i.val (f i).1 ε r := sub i _ (hf i).2
  have bm {w : M} : w ε b ↔ ∃ i : El a, i.val ε s ∧ w = (f i).1 :=
    mem_slice (p := fun i : El a => i.val ε s) (by fun_prop) df.fst
  refine ⟨b,r,?_,mem_un.mpr (.inr (mem_sng.mpr rfl))⟩
  intro t ht
  rcases mem_un.mp ht with g|g
  · obtain ⟨i,h⟩ := (hq _).mp g
    obtain ⟨u,v,e,l⟩ := (hf i).1 _ h
    exact ⟨u,v,e,l.mono (sub i)⟩
  · refine ⟨a,b,mem_sng.mp g,fun j hj l => ⟨_,bm.mpr ⟨⟨j,hj⟩,l,rfl⟩,avail ⟨j,hj⟩⟩,?_⟩
    intro w hw
    obtain ⟨i,hi,rfl⟩ := bm.mp hw
    exact ⟨_,i.property,hi,avail i⟩

def pi (s x : M) : M := (total s x).choose

theorem at_pi (s x : M) : At s x (pi s x) := (total s x).choose_spec

@[fun_prop] theorem dpi {s x : A → M} (hs : Df M s) (hx : Df M x) :
    Df M (fun a => pi (s a) (x a)) :=
  Df.of_unique (p := fun a b => At (s a) (x a) b) (by fun_prop)
    fun _ _ => ⟨fun h => unique _ _ _ _ h (at_pi _ _),fun e => e.symm ▸ at_pi _ _⟩

theorem mem {b : M} : b ε pi s x ↔ ∃ y, y ε x ∧ y ε s ∧ b = pi s y := by
  obtain ⟨p,g,h⟩ := at_pi s x
  constructor
  · intro l
    obtain ⟨i,hi,t,e⟩ := (g.step h).2 _ l
    exact ⟨i,hi,t,unique s i _ _ ⟨p,g,e⟩ (at_pi _ _)⟩
  · rintro ⟨y,hy,t,rfl⟩
    obtain ⟨c,hc,e⟩ := (g.step h).1 y hy t
    rwa [unique s y _ _ (at_pi _ _) ⟨p,g,e⟩]

theorem into (hy : y ε s) (h : y ε x) : pi s y ε pi s x := mem.mpr ⟨y,h,hy,rfl⟩

end Trace
end
end Puente
