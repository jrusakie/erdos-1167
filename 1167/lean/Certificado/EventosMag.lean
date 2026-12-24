import Certificado.ColumnasMag

/-! All sufficiently late marked levels have the required protection
and enough room for every branch index. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} {d : Data c W} (r : Layout d)
  (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

namespace Layout

def high (a : k.V) := r.J (a,r.y,r.P.before a)
def mid (a : k.V) (y : W) := r.H (a,y,r.P.before a)
def low (a : k.V) (y : W) := r.F (a,y,r.P.before a)

theorem topR : d.hi.p.R r.y := d.hi.p.sub _ r.top
theorem midY : d.mid.p.Y r.y := d.hi.sub _ r.topR
theorem midR : d.mid.p.R r.y := d.mid.p.sub _ r.midY
theorem lowY : d.lo.p.Y r.y := d.mid.sub _ r.midR
theorem lowR : d.lo.p.R r.y := d.lo.p.sub _ r.lowY

theorem df_mid :
    Df M (fun z : k.V × W => r.mid z.1 z.2) := by
  unfold mid Pool.before past; fun_prop

theorem df_high : Df M r.high := by unfold high Pool.before past; fun_prop

theorem high_strict (a : k.V) : StrictMono (r.high a) :=
  (r.third a _ _ r.top (r.P.tiny c.a a)).1

theorem mid_strict (a : k.V) {y : W} (v : d.mid.p.Y y) : StrictMono (r.mid a y) :=
  (r.second a _ _ v (r.P.tiny c.a a)).1

end Layout

structure Late (i : χ.V) (a : k.V) : Prop where
  live : Live d G (r.P.R a) i a
  high : χ.val < a.val

def Tail (b : χ.V) := ∀ i, b < i → ∀ a, Here G i a → Late r G i a

theorem tail : ∃ b, Tail r G b := by
  obtain ⟨b,h⟩ := eventually_live d G (Q := fun x z => r.P.R x z) (by fun_prop) r.P.small
  have l := (Ic.lt_exp χ).trans c.small
  obtain ⟨y,i,w,v⟩ := here_later G ⟨χ.val,l⟩
  refine ⟨max b i,?_⟩
  intro j u a z
  obtain ⟨f,m⟩ := max_lt_iff.mp u
  exact ⟨h _ f _ z,v.trans ((w.lt z).mpr m)⟩

variable {r G} {i : χ.V} {a l : k.V} {y z : W}

def index (c : Sequence k χ) (j : χ.V) : k.V :=
  ⟨j.val,j.property.trans (show χ.val < k.val from (Ic.lt_exp χ).trans c.small)⟩

omit g in
theorem Late.lt (h : Late r G i a) (j : χ.V) : index c j < a := j.property.trans h.high

theorem index_mono (c : Sequence k χ) : StrictMono (index c) := fun _ _ e => e
theorem index_df (c : Sequence k χ) : Df M (index c) := by unfold index; fun_prop

namespace Layout
variable (r)

theorem root : r.P.R a r.y := r.P.include_before (r.P.root a)

theorem in_high (u : l < a) : r.P.R a (r.high a l) :=
  r.P.include_column (r.P.root a) u 2

theorem in_mid (m : r.P.before a y) (u : l < a) : r.P.R a (r.mid a y l) :=
  r.P.include_column m u 1

theorem in_low (m : r.P.before a y) (u : l < a) : r.P.R a (r.low a y l) :=
  r.P.include_column m u 0

end Layout
end
end Puente.Mag.Levels
