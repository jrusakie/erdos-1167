import Certificado.Objetos

/-!
Standard finite cardinalities in the first-order sentence. Finite maps
are coded even without a closure assumption on arbitrary countable maps.
-/
namespace Puente
open StdTypes Erdos1167.FO.Controls
noncomputable section

variable {M A X : Type} [SetModel M] [Cod M A] [Cod M X]
local notation "E" => (SetModel.E (M := M))

@[fun_prop] theorem Df.edge {f x y : A → M} (df : Df M f) (dx : Df M x) (dy : Df M y) :
    Df M (fun a => Edge E (f a) (x a) (y a)) :=
  ((dx.pr dy).mem df).congrP fun _ => Reading.edge

@[fun_prop] theorem Df.funOn {f d : A → M} (df : Df M f) (dd : Df M d) :
    Df M (fun a => FunOn E (f a) (d a)) := by
  simp only [FunOn,Reading.opair]
  fun_prop

@[fun_prop] theorem Df.isInj {f d b : A → M} (df : Df M f) (dd : Df M d) (db : Df M b) :
    Df M (fun a => IsInj E (f a) (d a) (b a)) := by
  unfold IsInj
  fun_prop

@[fun_prop] theorem Df.leObj {d b : A → M} (dd : Df M d) (db : Df M b) :
    Df M (fun a => Erdos1167.FO.Controls.Le E (d a) (b a)) := by
  unfold Erdos1167.FO.Controls.Le
  fun_prop

@[fun_prop] theorem Df.sizeObj {d b : A → M} (dd : Df M d) (db : Df M b) :
    Df M (fun a => Size E (d a) (b a)) := by
  unfold Size
  fun_prop

namespace Reading

theorem finite_size (n : ℕ) (s : M) :
    Size E (numeral M n).val s ↔ Nonempty (Fin n ≃ El s) := by
  have : Finite (El (numeral M n).val) := Finite.of_equiv _ (standardFin M n)
  rw [size]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨(standardFin M n).trans (Equiv.ofBijective g hg)⟩
  · rintro ⟨e⟩
    let g := (standardFin M n).symm.trans e
    exact ⟨⟨g,finite_map g⟩,g.bijective⟩

def members (M : Type) [SetModel M] {X : Type} [Cod M X] (s : Finset X) : M :=
  compr (fun x => x ∈ s)

variable [Small M X]

theorem mem_members (s : Finset X) (x : M) :
    x ε members M s ↔ ∃ a : X, x = cd a ∧ a ∈ s := mem_compr (finite_df s.finite_toSet)

theorem cd_members (s : Finset X) (x : X) :
    (cd x : M) ε members M s ↔ x ∈ s := cd_mem_compr (finite_df s.finite_toSet)

theorem members_injective {s t : Finset X} : members M s = members M t ↔ s = t :=
  ⟨fun h => Finset.ext fun x => by rw [← cd_members (M := M),h,cd_members],congrArg _⟩

def elements (M : Type) [SetModel M] {X : Type} [Cod M X] [Small M X] (s : Finset X) :
    s ≃ El (members M s) := Equiv.ofBijective
  (fun a : s => (⟨cd a.val,(cd_members s a.val).mpr a.property⟩ : El _))
  ⟨fun a b e => Subtype.ext (cd_inj.mp (congrArg (fun t : El (members M s) => t.val) e)),
    fun x => by
      obtain ⟨a,e,h⟩ := (mem_members s x.val).mp x.property
      exact ⟨⟨a,h⟩,Subtype.ext e.symm⟩⟩

theorem size_members (s : Finset X) (n : ℕ) :
    Size E (numeral M n).val (members M s) ↔ n = s.card := by
  rw [finite_size]
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_congr (e.trans (elements M s).symm)
  · rintro rfl
    exact ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm.trans (elements M s)⟩

theorem finite_sub {s d : M} (n : ℕ) (h : Sub E s d) (k : Size E (numeral M n).val s) :
    ∃ t : Finset (El d), members M t = s ∧ t.card = n := by
  obtain ⟨e⟩ := (finite_size n s).mp k
  let f (i : Fin n) : El d := ⟨(e i).val,h _ (e i).property⟩
  let t := (Set.finite_range f).toFinset
  have ht : members M t = s := by
    refine set_ext fun x => ?_
    rw [mem_members]
    constructor
    · rintro ⟨a,rfl,ha⟩
      obtain ⟨i,rfl⟩ := (Set.Finite.mem_toFinset (Set.finite_range f)).mp ha
      exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨f i,(congrArg Subtype.val hi).symm,(Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩⟩
  exact ⟨t,ht,((size_members t n).mp (ht.symm ▸ k)).symm⟩

end Reading
open Reading

variable [Small M X] [StableOmega M]

@[fun_prop] theorem Df.members {s : A → Finset X} (ds : Df M s) :
    Df M (fun a => Reading.members M (s a)) :=
  Df.compr (p := fun a x => x ∈ s a) (Df.finite_iff.mp ds)

@[fun_prop] theorem Df.fin_card {s : A → Finset X} (ds : Df M s) :
    Df M (fun a => (s a).card) := by
  refine Df.of_unique (p := fun a n => Size E (numeral M n).val (Reading.members M (s a))) ?_
    (fun a n => size_members _ n)
  fun_prop

end
end Puente
