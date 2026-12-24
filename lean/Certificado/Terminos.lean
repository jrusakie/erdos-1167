import Certificado.Familias

/-!
Guarded assignments. A term gives at most one coordinate and bit once
a lower condition extending the current prefix is specified. Terms are
partial and different terms may duplicate the same assignment.
-/
namespace Puente.Prepare
open Filter Trace
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A]

def coords (n : ℕ) (x : M) := (pow : M → M)^[n] x

@[fun_prop] theorem coords_df (n : ℕ) {x : A → M} (dx : Df M x) :
    Df M (fun a => coords n (x a)) := by
  induction n with
  | zero => exact dx
  | succ n ih =>
    simp only [coords,Function.iterate_succ_apply']
    exact ih.pow

def pool (L W : M) := pow (pairSpace L (pairSpace W (all M Prop)))

def fires (L t r x : M) (b : Prop) : Prop :=
  ∃ q, q ε L ∧ incl q r ∧ pr q (pr x (cd b)) ε t

def Coherent (L W p R : M) : Prop :=
  ∀ r, r ε L → incl p r →
    ∀ t, t ε R → ∀ u, u ε R → ∀ x, x ε W → ∀ y, y ε W → ∀ b c : Prop,
      fires L t r x b → fires L u r y c → (t = u → x = y) ∧ (x = y → b = c)

def Allowed (K L W p R : M) : Prop :=
  incl R (pool L W) ∧ Ic.card R < Ic.card K ∧ Coherent L W p R

@[fun_prop] theorem pool_df {l w : A → M} (dl : Df M l) (dw : Df M w) :
    Df M (fun a => pool (l a) (w a)) := by unfold pool; fun_prop

@[fun_prop] theorem fires_df {l t r x : A → M} {b : A → Prop} (dl : Df M l)
    (dt : Df M t) (dr : Df M r) (dx : Df M x) (db : Df M b) :
    Df M (fun a => fires (l a) (t a) (r a) (x a) (b a)) := by unfold fires; fun_prop

@[fun_prop] theorem coherent_df {l w p r : A → M} (dl : Df M l) (dw : Df M w)
    (dp : Df M p) (dr : Df M r) : Df M (fun a => Coherent (l a) (w a) (p a) (r a)) := by
  unfold Coherent
  fun_prop

@[fun_prop] theorem allowed_df {k l w p r : A → M} (dk : Df M k) (dl : Df M l)
    (dw : Df M w) (dp : Df M p) (dr : Df M r) :
    Df M (fun a => Allowed (k a) (l a) (w a) (p a) (r a)) := by unfold Allowed; fun_prop

variable {K L W p q R T r x y t u : M} {b : Prop}

theorem fires.mono (h : fires L t p x b) (l : incl p r) : fires L t r x b := by
  obtain ⟨a,ha,s,e⟩ := h
  exact ⟨a,ha,s.trans l,e⟩

theorem Coherent.mono (c : Coherent L W p R) (a : incl p q) (e : incl T R) :
    Coherent L W q T :=
  fun _ hr s _ ht _ hu => c _ hr (a.trans s) _ (e _ ht) _ (e _ hu)

theorem Allowed.mono (c : Allowed K L W p R) (a : incl p q) (e : incl T R) :
    Allowed K L W q T :=
  ⟨e.trans c.1,e.card.trans_lt c.2.1,c.2.2.mono a e⟩

theorem Allowed.empty {i : Ic M} (h : Ic.omega M ≤ i) : Allowed i.set L W p emp :=
  ⟨incl.empty _,(Ic.card_emp h).trans_eq (Ic.card_set i).symm,
    fun _ _ _ a ha => (not_mem_emp a ha).elim⟩

def encode (p x : M) (b : Prop) : M := sng (pr p (pr x (cd b)))

@[fun_prop] theorem encode_df {p x : A → M} {b : A → Prop} (dp : Df M p) (dx : Df M x)
    (db : Df M b) : Df M (fun a => encode (p a) (x a) (b a)) := by unfold encode; fun_prop

theorem encode_pool (hp : p ε L) (hx : x ε W) : encode p x b ε pool L W :=
  mem_pow.mpr fun _ e => (mem_sng.mp e).symm ▸ mem_pairSpace hp (mem_pairSpace hx (mem_all b))

theorem fires_encode {c : Prop} (hp : p ε L) :
    fires L (encode p x b) r y c ↔ incl p r ∧ y = x ∧ c = b := by
  simp only [fires,encode,mem_sng,pr_inj,cd_inj]
  exact ⟨fun ⟨_,_,h,e,g⟩ => ⟨e ▸ h,g⟩,fun ⟨h,g⟩ => ⟨_,hp,h,rfl,g⟩⟩

end
end Puente.Prepare
