import Certificado.EventosMag

/-! The evaluated equations for one point of a column. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} (d : Data c W) (G : GenericFilter c.Forcing)
  [g : Fact (Gen M G)]

structure Entry (X Z : W → Prop) (y w : W) (i : χ.V) : Prop where
  gap : Gap X y Z w
  near : ∀ z, Z z → d.col G z w y = d.rowVal G y z i
  same : ∀ x, Z x → ∀ z, Z z → d.col G x z w = d.col G x z y

structure Full (X Z : W → Prop) (y w : W) (i : χ.V) : Prop extends Entry d G X Z y w i where
  left : ∀ z, Z z → d.rowVal G z w = d.rowVal G z y
  right : ∀ z, Z z → d.rowVal G w z = d.rowVal G y z
  centre : d.rowVal G y w = (d.mat G y i).1 ∧ d.rowVal G w y = (d.mat G y i).2

variable {d G} {r : Layout d} {Z X Q : W → Prop} {y w : W} {i : χ.V} {a l : k.V}

theorem Live.entry (h : Live d G Q i a) (my : Q y) (mw : Q w)
    (s : ∀ x, Z x → Q x) (t : Gap X y Z w) (b : Basic d.lo Z y w a) :
    Entry d G X Z y w i :=
  ⟨t,fun z u => h.near b my mw (s z u) u,
    fun x u z v => h.same b my mw (s x u) (s z v) u v⟩

theorem Live.full (h : Live d G Q i a) (my : Q y) (mw : Q w)
    (s : ∀ x, Z x → Q x) (t : Gap X y Z w) (b : Middle d.mid Z y w a) :
    Full d G X Z y w i :=
  ⟨h.entry my mw s t b.toBasic,fun z u => h.left b my mw (s z u) u,
    fun z u => h.right b my mw (s z u) u,h.centre b my mw⟩

namespace Layout
variable (r)
def Z0 (a : k.V) (y : W) (l : k.V) := prior d.lo.p (r.P.before a) y (r.low a y) l
def Z1 (a : k.V) (y : W) (l : k.V) := prior d.mid.p (r.P.before a) y (r.mid a y) l
def Z2 (a : k.V) (l : k.V) := prior d.hi.p (r.P.before a) r.y (r.high a) l

theorem mid_result (u : d.mid.p.Y y) (a l : k.V) :
    Gap d.mid.p.R y (r.Z1 a y l) (r.mid a y l) ∧ Middle d.mid (r.Z1 a y l) y (r.mid a y l) a :=
  (r.second a y _ u (r.P.tiny c.a a)).2 l
theorem high_result (a l : k.V) :
    Gap d.hi.p.R r.y (r.Z2 a l) (r.high a l) ∧ Middle d.mid (r.Z2 a l) r.y (r.high a l) a ∧
      singles d.A (r.high a l,a) = singles d.A (r.y,a) :=
  (r.third a r.y _ r.top (r.P.tiny c.a a)).2 l

theorem past1 {z : W} (s : r.P.before a z) (v : d.mid.p.R z) (n : z ≠ y) (l : k.V) :
    r.Z1 a y l z := ⟨v,n,.inl s⟩
theorem prev1 (u : d.mid.p.Y y) {j : k.V} (v : j < l) (a : k.V) :
    r.Z1 a y l (r.mid a y j) :=
  ⟨(r.mid_result u a j).1.1,(r.mid_result u a j).1.2.1.ne,.inr ⟨j,v,rfl⟩⟩
theorem prev2 {j : k.V} (v : j < l) (a : k.V) :
    r.Z2 a l (r.high a j) :=
  ⟨(r.high_result a j).1.1,(r.high_result a j).1.2.1.ne,.inr ⟨j,v,rfl⟩⟩
end Layout

namespace Late
variable (h : Late r G i a)
include h

theorem low (m : r.P.before a y) (n : d.lo.p.Y y) (v : l < a) :
    Entry d G d.lo.p.R (r.Z0 a y l) y (r.low a y l) i := by
  obtain ⟨t,b⟩ := (r.first a y _ n (r.P.tiny c.a a)).2 l
  refine h.live.entry (r.P.include_before m) (r.in_low m v) ?_ t b
  rintro z ⟨_,_,u|⟨j,w,rfl⟩⟩
  · exact r.P.include_before u
  exact r.in_low m (w.trans v)

theorem mid (m : r.P.before a y) (n : d.mid.p.Y y) (v : l < a) :
    Full d G d.mid.p.R (r.Z1 a y l) y (r.mid a y l) i := by
  obtain ⟨t,b⟩ := r.mid_result n a l
  refine h.live.full (r.P.include_before m) (r.in_mid m v) ?_ t b
  rintro z ⟨_,_,u|⟨j,w,rfl⟩⟩
  · exact r.P.include_before u
  exact r.in_mid m (w.trans v)

theorem top (v : l < a) :
    Full d G d.hi.p.R (r.Z2 a l) r.y (r.high a l) i ∧ d.mat G (r.high a l) = d.mat G r.y := by
  obtain ⟨t,b,g⟩ := r.high_result a l
  refine ⟨h.live.full r.root (r.in_high v) ?_ t b,h.live.last r.root (r.in_high v) g⟩
  rintro z ⟨_,_,u|⟨j,w,rfl⟩⟩
  · exact r.P.include_before u
  exact r.in_high (w.trans v)
end Late
end
end Puente.Mag.Levels
