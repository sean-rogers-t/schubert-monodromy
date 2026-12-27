module

public import ThreeGlobal.ExchangeDecrease

/-!
# The quotient action on nearest components

Every solution of the auxiliary problem determines one original
component. In particular, the component index is retained even when
abstract subquotient labels agree in different components.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


def connection (ar : ι → Arrows n L) (r b : VectorZ ι n) : Setoid (Fiber ar r) :=
  ⟨Path b,⟨fun _ => .refl,fun h => path_symm h,fun h k => h.trans k⟩⟩

abbrev Index (ar : ι → Arrows n L) (r b : VectorZ ι n) := Quotient (connection ar r b)

def index (b : VectorZ ι n) (X : Fiber ar r) : Index ar r b := Quotient.mk _ X

theorem index_eq : index b X = index b Y ↔ Path b X Y := Quotient.eq

theorem index_onto : Function.Surjective (index (ar := ar) (r := r) b) :=
  Quotient.mk_surjective

def onIndex (b : VectorZ ι n) (g : fixing K ar) : Index ar r b → Index ar r b :=
  Quotient.map (action K ar r g) (fun _ _ => path_move g)

def indexAction (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r b : VectorZ ι n) : fixing K ar →* Perm (Index ar r b) where
  toFun g :=
    { toFun := onIndex b g
      invFun := onIndex b g⁻¹
      left_inv := fun x => Quotient.inductionOn x (fun X =>
        congrArg (index b) (show action K ar r g⁻¹ (action K ar r g X) = X by
          rw [map_inv,Perm.inv_def,Equiv.symm_apply_apply]))
      right_inv := fun x => Quotient.inductionOn x (fun X =>
        congrArg (index b) (show action K ar r g (action K ar r g⁻¹ X) = X by
          rw [map_inv,Perm.inv_def,Equiv.apply_symm_apply])) }
  map_one' := Perm.ext fun x => Quotient.inductionOn x fun X =>
    congrArg (index b) (show action K ar r 1 X = X by rw [map_one]; rfl)
  map_mul' g h := Perm.ext fun x => Quotient.inductionOn x fun X =>
    congrArg (index b) (show action K ar r (g*h) X = action K ar r g (action K ar r h X)
      by rw [map_mul]; rfl)

theorem index_action (g : fixing K ar) (X : Fiber ar r) :
    index b (action K ar r g X) = indexAction K ar r b g (index b X) := rfl

theorem mem_stabilizer (g : fixing K ar) :
    g ∈ stabilizer K b P ↔ indexAction K ar r b g (index b P) = index b P :=
  index_eq.symm.trans eq_comm

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Problem.index_orbit (q : Problem K ar r) (P : Fiber ar r) (i : Index ar r b) :
    ∃ g, indexAction K ar r b g (index b P) = i := by
  obtain ⟨X,rfl⟩ := index_onto i
  obtain ⟨g,hg⟩ := q.orbit P X
  exact ⟨g,congrArg (index b) hg⟩

namespace Way

theorem class_map (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) :
    ∃ f : w.Faces ar r b → Index ar r b,
      (∀ A X, f A = index b X ↔ w.belongs b X A) ∧
      ∀ g A, f (action K ar (w.dimension r b) g A) = indexAction K ar r b g (f A) := by
  choose U V e eq using w.occurs q m iso
  have incA (A : w.Faces ar r b) : w.inc b (U A) A := by
    have h := w.inc_cut (e A)
    rwa [eq A] at h
  have test (A : w.Faces ar r b) (X) :
      index b (U A) = index b X ↔ w.belongs b X A :=
    ⟨fun k => ⟨⟨U A,path_symm (index_eq.mp k)⟩,incA A⟩,
      fun h => index_eq.mpr (path_symm (w.unique_part q m h (incA A)))⟩
  refine ⟨fun A => index b (U A),test,fun g A => ?_⟩
  exact (test _ _).mpr ((w.belongs_move g _).mpr ((test A _).mp rfl))

end Way

end ThreePlane.Exchange
