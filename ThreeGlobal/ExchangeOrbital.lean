module

public import ThreeGlobal.ExchangeDichotomy
public import ThreeGlobal.ExchangeImages
public import ThreeGlobal.ExchangeBridge
public import ThreeGlobal.ProfileCentral

/-!
# Nearest ordered pairs and change of the permutation action

The algebraic bridge gives both inclusions of permutation images.
The ordered-pair theorem transfers to a chosen displacement and survives
the bijective branch of the canonical reduction.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable [Fintype ι] {b d t : VectorZ ι n}


open ThreePlane.Place ThreePlane.Bridge ThreePlane.Frame ThreePlane.Cover Letters

/-- The ordered pairs of the specified distance form at most one orbit. -/
def Orbital (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r b : VectorZ ι n) : Prop :=
  ∀ X Y U V : Fiber ar r, Edge b X Y → Edge b U V →
    ∃ g : fixing K ar, action K ar r g X = U ∧ action K ar r g Y = V

omit [Fintype ι] in
theorem Orbital.twice (o : Orbital K ar r b)
    (complete : ∀ X Y : Fiber ar r, X ≠ Y → Edge b X Y) : Twice (action K ar r) :=
  fun X Y U V h k => o X Y U V (complete _ _ h) (complete _ _ k)

variable {f : Fiber ar r → Fiber ar t}

theorem Reduction.same (u : Reduction K ar r b t f) (i : Reindex b d f) :
    SameAction (action K ar r) (action K ar t) (Equiv.ofBijective f i.bijective) :=
  SameAction.of_equivariant u.equivariant

theorem Reduction.orbital (u : Reduction K ar r b t f) (i : Reindex b d f)
    (o : Orbital K ar r b) : Orbital K ar t d := by
  intro X Y U V h k
  obtain ⟨x,rfl⟩ := u.onto X
  obtain ⟨y,rfl⟩ := u.onto Y
  obtain ⟨z,rfl⟩ := u.onto U
  obtain ⟨w,rfl⟩ := u.onto V
  obtain ⟨g,hg,kg⟩ := o x y z w ((i.edges x y).mpr h) ((i.edges z w).mpr k)
  exact ⟨g, (u.equivariant g x).symm.trans (congrArg f hg),
    (u.equivariant g y).symm.trans (congrArg f kg)⟩

variable [CharZero K] [IsAlgClosed L]

theorem Minimum.noncomplete_reduction (m : Minimum ar r b) (q : Problem K ar r)
    (p : Primitive (action K ar r)) (nt : ¬ Twice (action K ar r)) (o : Orbital K ar r b) :
    ∃ t d, ∃ f : Fiber ar r → Fiber ar t, Reduction K ar r b t f ∧ Reindex b d f := by
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  rcases u.dichotomy m with c|⟨d,i⟩
  · exfalso
    obtain ⟨X,Y,e⟩ := m.attains
    suffices con : ∀ U V, f U = f V by
      exact nt (o.twice (fun U V h => ((c U V).mp (con U V)).resolve_left h))
    by_contra! h
    have inj := p.separates f
      (fun g A B e => by rw [u.equivariant,u.equivariant,e]) h
    exact m.ne e (inj ((c X Y).mpr (Or.inr e)))
  · exact ⟨t,d,f,u,i⟩

theorem SameAction.twice {G J Ω Ψ : Type*} [Group G] [Group J]
    {π : G →* Equiv.Perm Ω} {ρ : J →* Equiv.Perm Ψ} {e : Ω ≃ Ψ}
    (h : SameAction π ρ e) (p : Twice π) : Twice ρ := by
  intro X Y U V x y
  obtain ⟨A,rfl⟩ := e.surjective X
  obtain ⟨B,rfl⟩ := e.surjective Y
  obtain ⟨C,rfl⟩ := e.surjective U
  obtain ⟨D,rfl⟩ := e.surjective V
  obtain ⟨g,a,c⟩ := p A B C D (fun k => x (congrArg e k)) (fun k => y (congrArg e k))
  obtain ⟨j,hj⟩ := h.forward g
  exact ⟨j, (hj A).symm.trans (congrArg e a), (hj B).symm.trans (congrArg e c)⟩

variable {k m : ℕ} {parts : ι → Fin k → ℕ} {s : Shape parts n m}

omit [IsAlgClosed L] [CharZero K] in
theorem PacketBridge.same (p : PacketBridge K s ar) :
    SameAction (geometricAction K n m parts) (action K ar (ranks (heights s) k)) p.equiv := by
  constructor
  · intro σ
    obtain ⟨τ,hτ,h⟩ := p.lift σ
    exact ⟨⟨τ,hτ⟩,fun X => Subtype.ext (funext (h X)).symm⟩
  · intro g
    obtain ⟨σ,h⟩ := p.descend g.val g.property
    exact ⟨σ,fun X => Subtype.ext (funext (h X)).symm⟩

omit [IsAlgClosed L] in
theorem PacketBridge.orbital (p : PacketBridge K s ar) (b : VectorZ ι n) :
    Orbital K ar (ranks (heights s) k) b := by
  intro X Y U V h k'
  obtain ⟨A,rfl⟩ := p.equiv.surjective X
  obtain ⟨B,rfl⟩ := p.equiv.surjective Y
  obtain ⟨C,rfl⟩ := p.equiv.surjective U
  obtain ⟨D,rfl⟩ := p.equiv.surjective V
  have r := h.ranks.1.trans k'.ranks.1.symm
  have hh := congrFun r none
  rw [p.center,p.center] at hh
  obtain ⟨σ,l,v⟩ := (orbit_iff_center s A B C D).mpr (Int.ofNat_inj.mp hh)
  obtain ⟨g,hg⟩ := p.same.forward σ
  exact ⟨g,(hg A).symm.trans (congrArg p.equiv l),(hg B).symm.trans (congrArg p.equiv v)⟩

end ThreePlane.Exchange
