import Certificado.Cardinales

/-!
The internal successor cardinal is precisely the Hartogs ordinal. The
use of Cantor's diagonal only requires internally definable functions.
-/
namespace Puente
noncomputable section
variable {M : Type} [SetModel M] {α β γ : Type} [Cod M α] [Cod M β] [Cod M γ]

theorem Emb.cantor [Small M α] : ¬ Emb M (Fn M α Prop) α := by
  intro h
  have : Nonempty (Fn M α Prop) := ⟨⟨fun _ => False,by fun_prop⟩⟩
  obtain ⟨_,df,hf⟩ := h.surj
  exact Puente.cantor df hf

namespace Ic

def mk (M : Type) [SetModel M] (α : Type) [Cod M α] [Small M α] : Ic M :=
  card (all M α)

theorem to_mk (M : Type) [SetModel M] (α : Type) [Cod M α] [Small M α] :
    Emb M α (El (mk M α).set) := (emb_all α).trans (to_card _)

theorem from_mk (M : Type) [SetModel M] (α : Type) [Cod M α] [Small M α] :
    Emb M (El (mk M α).set) α := (from_card _).trans (all_emb α)

@[simp] theorem mk_el (a : M) : mk M (El a) = card a := by
  unfold mk
  exact le_antisymm (card_le.mpr (all_emb _)) (card_le.mpr (emb_all _))

theorem mk_le [Small M α] [Small M β] : mk M α ≤ mk M β ↔ Emb M α β := by
  rw [le_iff]
  exact ⟨fun h => (to_mk _ _).trans (h.trans (from_mk _ _)),
    fun h => (from_mk _ _).trans (h.trans (to_mk _ _))⟩

theorem mk_lt [Small M α] [Small M β] : mk M α < mk M β ↔ ¬ Emb M β α :=
  (not_le (a := mk M β) (b := mk M α)).symm.trans (not_congr mk_le)

theorem card_lt {X : M} {k : Ic M} : card X < k ↔ ¬ Emb M (El k.set) (El X) := by
  simpa only [mk_el,card_set] using (mk_lt (M := M) (α := El X) (β := El k.set))

def exp (k : Ic M) := card (pow k.set)

theorem lt_exp (k : Ic M) : k < k.exp := by
  rw [exp,lt_iff]
  exact fun h => Emb.cantor ((emb_pow k.set).trans ((to_card _).trans h))

theorem least_gt (k : Ic M) : ∃ t : Ic M, k < t ∧ ∀ l, k < l → t ≤ l :=
  IWO.min (M := M) (p := fun t => k < t) (by fun_prop) ⟨_,lt_exp k⟩

def succ (k : Ic M) := (least_gt k).choose

theorem lt_succ (k : Ic M) : k < k.succ := (least_gt k).choose_spec.1
theorem succ_le {k l : Ic M} : k.succ ≤ l ↔ k < l :=
  ⟨fun e => (lt_succ k).trans_le e,(least_gt k).choose_spec.2 l⟩

theorem lt_succ_iff {k l : Ic M} : l < k.succ ↔ l ≤ k := by
  rw [← not_le,succ_le,not_lt]

theorem succ_mono {k l : Ic M} (h : k ≤ l) : k.succ ≤ l.succ :=
  succ_le.mpr (h.trans_lt (lt_succ _))

/-- The order type of a well-order need not be a cardinal. -/
theorem mem_iff {a : M} (ha : On a) (k : Ic M) : a ε k.set ↔ card a < k := by
  rw [card_lt]
  refine ⟨maximal,fun n => ?_⟩
  exact Od.lt_def.mp (lt_of_not_ge (a := (⟨a,ha⟩ : Od M)) (b := k.val) fun b => n (Od.mono b))

theorem hartogs {a : M} (ha : On a) (k : Ic M) :
    a ε k.succ.set ↔ Emb M (El a) (El k.set) := by
  rw [mem_iff ha,lt_succ_iff,← card_le,card_set]

theorem exp_eq (a : M) : (card a).exp = card (pow a) := by
  apply le_antisymm
  · exact card_le.mpr ((pow_emb _).trans ((from_card a).pow.trans (emb_pow _)))
  · exact card_le.mpr ((pow_emb _).trans ((to_card a).pow.trans (emb_pow _)))

theorem exp_mk [Small M α] : (mk M α).exp = mk M (Fn M α Prop) := by
  apply le_antisymm
  · unfold exp
    rw [← mk_el]
    exact mk_le.mpr ((pow_emb _).trans (from_mk _ _).pow)
  · unfold exp
    rw [← mk_el]
    exact mk_le.mpr ((to_mk _ _).pow.trans (emb_pow _))

def omega (M : Type) [SetModel M] := card (Puente.omega M)

theorem infinite [Small M α] : omega M ≤ mk M α ↔ Emb M (Om M) α := by
  simpa only [omega,Om,mk_el] using (mk_le (M := M) (α := Om M) (β := α))

end Ic

@[fun_prop] theorem Df.icSucc {f : γ → Ic M} (df : Df M f) :
    Df M (fun x => (f x).succ) := by
  refine Df.of_unique (p := fun x k => f x < k ∧ ∀ l, f x < l → k ≤ l)
    (by fun_prop) fun x k => ⟨fun h => le_antisymm (h.2 _ (Ic.lt_succ _)) (Ic.succ_le.mpr h.1),?_⟩
  rintro rfl
  exact (Ic.least_gt _).choose_spec

@[fun_prop] theorem Df.icExp {f : γ → Ic M} (df : Df M f) :
    Df M (fun x => (f x).exp) := by unfold Ic.exp; fun_prop

end
end Puente
