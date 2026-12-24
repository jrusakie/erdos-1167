import Certificado.Proximidad

/-! Every new family with small fibres has an ordinary table and a
ground diagram. Equality of table values suffices to reflect the colour. -/
namespace Puente.Cohen
open StdTypes Tuples Checked Points Tables OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Small M X] [Cod M W] [Small M W]
  {k : Ic M} {G : GenericFilter (Cohen k X)} [Fact (Gen M G)]
  {B : Type} [Cod (Ext M G) B] [Small (Ext M G) B] (u : Indexing G k)

abbrev ArrayTable (k : Ic M) (X W : Type) [Cod M X] [Small M X] [Cod M W] [Small M W] :=
  Table M (Cohen k X) (Task k W) k.V

def Reads (F : Family (target G k) (Ck M G W) B) (T : ArrayTable k X W) :=
  ∀ x y i j, T.Hit G (x,i) j → T.Hit G (y,i) j →
    F (ascend x,u.out (up i)) = F (ascend y,u.out (up i))

theorem has_table [Countable M] (a : (target G k).Inacc)
    {F : Family (target G k) (Ck M G W) B} (d : Narrow F) :
    ∃ T : ArrayTable k X W, Reads u F T := by
  obtain ⟨H,h⟩ := d.encode a
  let f (z : Ck M G (Task k W)) := u.back (H (ascend (dn z).1,u.out (up (dn z).2)))
  have d1 := Df.lift (M := M) (G := G) (f := fun z : Task k W => z.1) (by fun_prop)
  have d2 := Df.lift (M := M) (G := G) (f := fun z : Task k W => z.2) (by fun_prop)
  have df : Df (Ext M G) f := u.back.df.comp (H.df.comp
    ((df_ascend.comp d1).pair (u.out.df.comp d2)))
  obtain ⟨_,_,T,_,_,_,v⟩ := onto (G := G) (X := Task k W) (S := k.V) ⟨f,df⟩
  refine ⟨T,fun x y i j p q => h _ _ _ ?_⟩
  have e : f (up (x,i)) = f (up (y,i)) := Ck.ext (((v _ _).mp p).symm.trans ((v _ _).mp q))
  have g := congrArg u.out e
  unfold f at g
  rw [u.right,u.right] at g
  exact g

def labels (T : ArrayTable k X W) (E : Axes k X W) : Labels k W :=
  ⟨fun x => diagram T.data x (E x),by fun_prop⟩

omit [Small (Ext M G) B] in
theorem Reads.local_value [LinearOrder W] (a : k.Inacc)
    {F : Family (target G k) (Ck M G W) B} {T : ArrayTable k X W}
    (h : Reads u F T) {E : Axes k X W} (v : ∀ t, Detects T.data t (E t))
    (p : Scene k X W) (l : Extends p.D E) (g : Uniform p.R (labels T E))
    {Z : W → Prop} (s : ∀ x, Z x → p.R x) {y : W} (m : p.R y)
    {t : Triple W} (r : Within (add Z y) t) (i : k.V) :
    ∃ b, ∀ w, p.R w → Slot Z y w → Shadow G p.D y w Z b →
      F (ascend (move y w t),u.out (up i)) = F (ascend t,u.out (up i)) := by
  obtain ⟨f,ef⟩ := l
  obtain ⟨d,j,dj⟩ := continuous (G := G) a T E v t i
  obtain ⟨b,w⟩ := Ic.cf_bdd_on (by fun_prop : Df M (fun j => j < d))
    ((Ic.V_lt d).trans_eq a.eq.symm) f.df
  refine ⟨b,?_⟩
  intro x hx z c
  apply h _ _ _ j _ (dj t rfl (fun _ _ => rfl))
  refine dj _ (g (z.motion s m hx) r) ?_
  intro n hn
  have e := c t (f n) r (w n hn)
  rw [ef,ef] at e
  exact e.symm

omit [Small (Ext M G) B] in
theorem Reads.captures [LinearOrder W] (a : k.Inacc)
    {F : Family (target G k) (Ck M G W) B} {T : ArrayTable k X W}
    (h : Reads u F T) {E : Axes k X W} (v : ∀ t, Detects T.data t (E t))
    (p : Scene k X W) (l : Extends p.D E) (g : Uniform p.R (labels T E)) :
    (p.view u).Captures F := by
  intro y m Z s t r i
  have d : Within (add (fun x => Z (up x)) (dn y)) (descend t) :=
    fun j => (r j).imp_left (congrArg dn)
  obtain ⟨b,e⟩ := h.local_value u a v p l g (fun x => s (up x)) m d (dn (u.back i))
  refine ⟨u.out (up b),?_⟩
  intro w hw z c
  have h0 := (p.close_iff u).mp c
  rw [u.left] at h0
  have h1 := e (dn w) hw (fun x => z (up x)) h0
  change F (_,u.out (u.back i)) = F (t,u.out (u.back i)) at h1
  rw [u.right,← moved] at h1
  exact h1

end
end Puente.Cohen
