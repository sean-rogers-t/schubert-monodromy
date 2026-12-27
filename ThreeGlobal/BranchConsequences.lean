module

public import ThreeGlobal.BranchCoreInertia
public import ThreeGlobal.ExchangeObstruction

/-!
# The complete case on generic arrows and the remaining geometric input
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open ThreePlane.Cover Wreath

variable [CharZero K] [Fintype ι] [IsAlgClosed L]
    {f : Fiber ar r → Fiber ar t} {g : fixing K ar}

/-- A single nearest displacement in one inertia permutation suffices.
Every other moved point then has the same displacement. -/
theorem CliqueMap.signed_of_inertia (c : CliqueMap K ar r b t f)
    (q : Problem K ar r)
    (m : Minimum ar r b) (hg : g ∈ arrowInertia K ar) (edge : Edge b X (action K ar r g X)) :
    Signed (action K ar r) f dist₀ g := by
  have s := q.inertia_signed hg
  refine ⟨fun Y => ?_,s.involutive,s.signs⟩
  by_cases h : action K ar r g Y = Y
  · rw [h]
  apply Eq.symm
  apply (c.cliques Y _).mpr
  exact .inr ((q.inertia_shift hg Y X h (m.ne edge).symm).trans edge)

variable [IsAlgClosed K]

theorem Problem.balanced_symmetric (q : Problem K ar r)
    [Nontrivial (Fiber ar r)] (tr : Twice (action K ar r)) :
    Function.Surjective (action K ar r) := by
  let := q.finite
  apply symmetric _ tr
  obtain ⟨X⟩ := (inferInstance : Nonempty (Fiber ar r))
  obtain ⟨g,hg,ne,iv⟩ := q.exists_inertia_involution X
  have s := q.inertia_signed hg
  have orb : Wreath.Orbital (action K ar r) (fun _ => ()) :=
    fun _ _ _ _ _ hx _ hy => tr _ _ _ _ hx hy
  exact ⟨g,X,_,ne.symm,rfl,s.involutive X,fun Y h k =>
    s.other_fixed dist₀_invariant orb ne rfl h.symm k.symm⟩

/-- This classification allows all balanced ranks on the original arrows. -/
theorem Problem.balanced_primitive (q : Problem K ar r)
    [Nontrivial (Fiber ar r)] :
    Letters.Primitive (action K ar r) ↔ SubsetModel (action K ar r) := by
  let := q.finite
  refine ⟨fun p => ?_,fun model => model.primitive⟩
  by_cases tr : Twice (action K ar r)
  · exact model_of_symmetric (q.balanced_symmetric tr)
  exact q.primitive_model p tr

theorem Problem.nontrivial_quotient (q : Problem K ar r) (m : Minimum ar r b)
    (c : CliqueMap K ar r b t f) (bad : ¬SimpleSwap K ar r b) :
    Nontrivial (Fiber ar t) := by
  by_contra h
  have := not_nontrivial_iff_subsingleton.mp h
  obtain ⟨X,Y,e⟩ := m.attains
  have : Nontrivial (Fiber ar r) := ⟨X,Y,m.ne e⟩
  have tr : Twice (action K ar r) :=
    fun _ _ _ _ ne nh => c.orbital q _ _ _ _ (Subsingleton.elim _ _) ne
      (Subsingleton.elim _ _) nh
  classical
  obtain ⟨g,hg⟩ := q.balanced_symmetric tr (swap X Y)
  apply bad
  exact ⟨X,Y,e,g,by rw [hg,swap_apply_left],by rw [hg,swap_apply_right],
    fun Z h k => by rw [hg,swap_apply_of_ne_of_ne h k]⟩

/-- A minimal failure of the recursive theorem needs at least two cliques,
and every generator moving a point there moves the whole clique. -/
def HorizontalObstruction (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (d : ℕ) : Prop :=
  ∃ r b, Problem K ar r ∧ Nat.card (Fiber ar r) ≤ d ∧ Minimum ar r b ∧
    ¬ Recursive (action K ar r) ∧
    ∃ t, ∃ f : Fiber ar r → Fiber ar t, CliqueMap K ar r b t f ∧
      1 < Nat.card (Fiber ar t) ∧ Nat.card (Fiber ar t) < Nat.card (Fiber ar r) ∧
      Recursive (action K ar t) ∧
      ∀ g ∈ arrowInertia K ar, ∀ X, action K ar t g (f X) = f X → action K ar r g X = X

theorem Obstruction.horizontal {d : ℕ} (h : Obstruction K ar d true) :
    HorizontalObstruction K ar d := by
  obtain ⟨r,b,q,le,m,bad,t,f,c,lt,recQ,_,fixed⟩ := h
  have hor (g) (hg : g ∈ arrowInertia K ar) (X) (eq : action K ar t g (f X) = f X) :
      action K ar r g X = X := by
    by_contra ne
    have e := ((c.cliques X (action K ar r g X)).mp
      ((c.equivariant g X).trans eq).symm).resolve_left (Ne.symm ne)
    exact ne (by rw [fixed rfl g (c.signed_of_inertia q m hg e),Perm.one_apply])
  have : Nontrivial (Fiber ar t) := by
    obtain ⟨U,V,e⟩ := m.attains
    have : Nontrivial (Fiber ar r) := ⟨U,V,m.ne e⟩
    obtain ⟨g,hg,ne,_⟩ := q.exists_inertia_involution U
    exact ⟨_,_,mt (hor g hg U) ne⟩
  let := c.target.finite
  exact ⟨r,b,q,le,m,bad,t,f,c,Finite.one_lt_card_iff_nontrivial.mpr inferInstance,lt,recQ,hor⟩

end ThreePlane.Exchange
