import Certificado.Frontera

/-!
The internal cardinal sum with one. Infinite targets absorb the extra
point. Finite targets keep it. This concerns cardinal addition only.
-/
namespace Puente.Ic
open StdTypes Erdos1167.FO.Controls
noncomputable section

variable {M : Type} [SetModel M] {a b : M} {k l : Ic M}
local notation "E" => (SetModel.E (M := M))

theorem le1_iff : Le1 E a b ↔ card (suc a) ≤ card b := by
  rw [Reading.le1,card_le]
  constructor
  · rintro ⟨f,hi,c,miss⟩
    let R (x : El (suc a)) (y : El b) := (x.val = a ∧ y = c) ∨ ∃ u : El a, x.val = u.val ∧ y = f u
    obtain ⟨g,dg,hg⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) fun x => by
      rcases mem_suc.mp x.2 with h|h
      · exact ⟨_,.inr ⟨⟨_,h⟩,rfl,rfl⟩⟩
      · exact ⟨_,.inl ⟨h,rfl⟩⟩
    refine ⟨_,dg,fun x y e => Subtype.ext ?_⟩
    rcases hg x with ⟨ex,hx⟩|⟨u,ex,hx⟩ <;> rcases hg y with ⟨ey,hy⟩|⟨v,ey,hy⟩
    · exact ex.trans ey.symm
    · exact (miss _ (hy.symm.trans (e.symm.trans hx))).elim
    · exact (miss _ (hx.symm.trans (e.trans hy))).elim
    · exact ex.trans ((congrArg Subtype.val (hi (hx.symm.trans (e.trans hy)))).trans ey.symm)
  · rintro ⟨f,df,hi⟩
    let j (x : El a) : El (suc a) := ⟨x.val,mem_suc.mpr (.inl x.2)⟩
    let c : El (suc a) := ⟨a,mem_suc.mpr (.inr rfl)⟩
    refine ⟨⟨fun x => f (j x),by unfold j; fun_prop⟩,fun x y e =>
      Subtype.ext (congrArg (@Subtype.val M (fun x => x ε suc a)) (hi e)),f c,fun x e => ?_⟩
    have e' : x.val = a := congrArg Subtype.val (hi e)
    exact mem_irrefl a (by have t := x.2; rwa [e'] at t)

theorem suc_le (h : card a ≤ card b) : card (suc a) ≤ card (suc b) := by
  obtain ⟨f,df,hi⟩ := card_le.mp h
  refine le1_iff.mp (Reading.le1.mpr ⟨⟨fun x =>
    ⟨(f x).val,mem_suc.mpr (.inl (f x).property)⟩,by fun_prop⟩,
    fun x y e => hi (Subtype.ext (congrArg (@Subtype.val M (fun x => x ε suc b)) e)),
    ⟨b,mem_suc.mpr (.inr rfl)⟩,fun x e => ?_⟩)
  have ex : (f x).val = b := congrArg Subtype.val e
  exact mem_irrefl b (by have t := (f x).2; rwa [ex] at t)

def plus (k : Ic M) := card (suc k.set)

theorem plus_card (a : M) : (card a).plus = card (suc a) :=
  le_antisymm (suc_le (card_set _).le) (suc_le (card_set _).ge)

theorem le1 {a b : M} : Le1 E a b ↔ (card a).plus ≤ card b := by rw [plus_card,le1_iff]

theorem plus_mono (h : k ≤ l) : k.plus ≤ l.plus :=
  suc_le (by rw [card_set,card_set]; exact h)

theorem le_plus (k : Ic M) : k ≤ k.plus := by
  calc
    k = card k.set := (card_set _).symm
    _ ≤ _ := card_le.mpr (Emb.of_subset fun _ h => mem_suc.mpr (.inl h))

theorem plus_infinite (hi : omega M ≤ k) : k.plus = k := by
  have sq : Sq M (El k.set) := Sq.of_inf (card_le.mp (by rw [card_set]; exact hi))
  obtain ⟨a,b,ne⟩ := sq.two
  obtain ⟨f,df,inj⟩ := sq.emb
  refine le_antisymm (le_trans ?_ (card_set k).le) (le_plus k)
  exact le1_iff.mp (Reading.le1.mpr ⟨⟨fun x => f (a,x),by fun_prop⟩,
    fun _ _ e => congrArg Prod.snd (inj e),f (b,b),fun _ e => ne (congrArg Prod.fst (inj e))⟩)

theorem plus_nat (M : Type) [SetModel M] (n : ℕ) : (nat M n).plus = nat M (n+1) := by
  rw [← numeral_card,plus_card,← numeral_card]
  rfl

variable [StableOmega M]

theorem plus_lt (h : k < l) : k.plus < l.plus := by
  rcases le_or_gt (omega M) k with hi|hf
  · exact (plus_infinite hi).trans_lt (h.trans_le (le_plus _))
  obtain ⟨n,rfl⟩ := finite_iff.mp hf
  rw [plus_nat]
  rcases le_or_gt (omega M) l with li|lf
  · exact (nat_lt_omega _ _).trans_le (li.trans (le_plus _))
  obtain ⟨m,rfl⟩ := finite_iff.mp lf
  rw [plus_nat,nat_strict]
  exact Nat.succ_lt_succ (nat_strict.mp h)

theorem plus_le : k.plus ≤ l.plus ↔ k ≤ l :=
  ⟨fun h => le_of_not_gt fun g => not_lt_of_ge h (plus_lt g),plus_mono⟩

end
end Puente.Ic
