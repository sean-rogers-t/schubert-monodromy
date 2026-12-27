module

public import ThreeGlobal.ExchangeConverse

/-!
# Nearest components and their stabilizers

All components here are components of the ordinary undirected graph on
solutions. Nothing about primitiveness is required.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


abbrev Path (b : VectorZ ι n) (X Y : Fiber ar r) := ReflTransGen (Edge b) X Y

abbrev Part (b : VectorZ ι n) (X : Fiber ar r) := {Y // Path b X Y}

def base (b : VectorZ ι n) (X : Fiber ar r) : Part b X := ⟨X,.refl⟩

def Near (Y Z : Part b P) : Prop := Edge b Y.val Z.val

theorem path_symm (h : Path b X Y) : Path b Y X := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head e.symm

theorem path_move (g : fixing K ar) (h : Path b X Y) :
    Path b (action K ar r g X) (action K ar r g Y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.transport g)

theorem path_fixed {α : Type*} {p : Fiber ar r → α}
    (each : ∀ A B, Edge b A B → p A = p B) (h : Path b X Y) : p X = p Y := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (each _ _ e)

theorem path_internal (Y Z : Part b P) : ReflTransGen Near Y Z := by
  have path := (path_symm Y.property).trans Z.property
  suffices ∀ X, Path b Y.val X → ∀ h : Path b P X, ReflTransGen Near Y ⟨X,h⟩ from
    this _ path Z.property
  intro X h
  induction h with
  | refl => intro _; exact .refl
  | tail h e ih =>
    intro _
    exact (ih (Y.property.trans h)).tail e

theorem Contracts.components {f : Fiber ar r → Fiber ar t}
    (c : Contracts b f) (X Y : Fiber ar r) : f X = f Y ↔ Path b X Y := by
  constructor
  · intro e
    rcases (c X Y).mp e with rfl | h
    · exact .refl
    exact .single h
  exact path_fixed (fun A B h => (c A B).mpr (.inr h))

def stabilizer (K : Type) [Field K] [Algebra K L] (b : VectorZ ι n) (P : Fiber ar r) :
    Subgroup (fixing K ar) where
  carrier := {g | Path b P (action K ar r g P)}
  one_mem' := by simp only [Set.mem_ofPred_eq,map_one,Perm.one_apply]; exact .refl
  mul_mem' := by
    intro g h hg hh
    change Path b P (action K ar r (g*h) P)
    rw [map_mul,Perm.mul_apply]
    exact ReflTransGen.trans hg (path_move g hh)
  inv_mem' := by
    intro g hg
    have h := path_symm (path_move g⁻¹ (show Path b P (action K ar r g P) from hg))
    rwa [map_inv,Perm.inv_def,Equiv.symm_apply_apply] at h

theorem stabilizes (g : stabilizer K b P) : Path b P (action K ar r g.val P) := g.property

def partMove (g : stabilizer K b P) (X : Part b P) : Part b P :=
  ⟨action K ar r g.val X.val,(stabilizes g).trans (path_move g.val X.property)⟩

def partAction (K : Type) [Field K] [Algebra K L] (b : VectorZ ι n) (P : Fiber ar r) :
    stabilizer K b P →* Perm (Part b P) where
  toFun g :=
    { toFun := partMove g
      invFun := partMove g⁻¹
      left_inv U := Subtype.ext (show action K ar r g.val⁻¹ (action K ar r g.val U.val) = U.val by
        rw [map_inv,Perm.inv_def,Equiv.symm_apply_apply])
      right_inv U := Subtype.ext (show action K ar r g.val (action K ar r g.val⁻¹ U.val) = U.val by
        rw [map_inv,Perm.inv_def,Equiv.apply_symm_apply]) }
  map_one' := Perm.ext fun U => Subtype.ext (show action K ar r 1 U.val = U.val by rw [map_one]; rfl)
  map_mul' g h := Perm.ext fun U => Subtype.ext (show
    action K ar r (g.val*h.val) U.val = action K ar r g.val (action K ar r h.val U.val)
      by rw [map_mul]; rfl)

theorem part_val (g : stabilizer K b P) (X : Part b P) :
    (partAction K b P g X).val = action K ar r g.val X.val := rfl

theorem member_of_fix {g : fixing K ar} (X : Part b P)
    (hg : action K ar r g X.val = X.val) : g ∈ stabilizer K b P := by
  have h := path_move g X.property
  rw [hg] at h
  exact X.property.trans (path_symm h)

theorem part_transitive (o : Orbital K ar r b) (X Y Z W : Part b P)
    (xy : Near X Y) (zw : Near Z W) :
    ∃ g, partAction K b P g X = Z ∧ partAction K b P g Y = W := by
  obtain ⟨g,hg,kg⟩ := o X.val Y.val Z.val W.val xy zw
  have h := path_move g X.property
  rw [hg] at h
  exact ⟨⟨g,Z.property.trans (path_symm h)⟩,Subtype.ext hg,Subtype.ext kg⟩

end ThreePlane.Exchange
