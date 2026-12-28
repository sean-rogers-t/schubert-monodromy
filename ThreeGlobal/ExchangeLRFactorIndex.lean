module

public import ThreeGlobal.ExchangeLRSliceSplit
public import ThreeGlobal.ExchangeLRProductPart

/-! Identify diagonal splitting indices with partitions of the required size. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent Product

variable {p : Fin k → Fin (k+m)} {l : List (Part k m)}

def complement (hp : StrictMono p) : Part k m :=
  ofRows (label p) (label_mono hp) fun j => (label_bound hp j).trans (by omega)

theorem complement_dual (hp : StrictMono p) :
    get (dual (complement hp)) = dualLabel p := by
  funext i
  have hi := bounds hp i.rev
  change m - (k+m-k+i.rev.val - (p i.rev).val) = (p i.rev).val-i.rev.val
  omega

theorem comp_size (hp : StrictMono p) :
    size (dual (complement hp)) = dim .upper p := by
  unfold size
  rw [complement_dual,dual_area]

def position (x : Part k m) (j : Fin k) : Fin (k+m) :=
  ⟨m+j.val - get x j,by omega⟩

theorem pos_strict (x : Part k m) : StrictMono (position x) := by
  intro i j h
  have e := mono x h.le
  have v := Product.bound x i
  simp only [position,Fin.mk_lt_mk]
  omega

theorem comp_pos (x : Part k m) : complement (pos_strict x) = x := by
  apply get_injective
  funext i
  have := Product.bound x i
  change k+m-k+i.val - (m+i.val-get x i) = get x i
  omega

theorem pos_comp (hp : StrictMono p) : position (complement hp) = p := by
  funext i
  apply Fin.ext
  have := bounds hp i
  change m+i.val-(k+m-k+i.val-(p i).val) = (p i).val
  omega

def splitEquiv (l : List (Part k m)) : Split (labels l) (k+m) ≃
    {x : Part k m // size x = (l.map size).sum} where
  toFun u := ⟨dual (complement u.property.1),
    (comp_size u.property.1).trans (u.property.2.trans (labels_sum l))⟩
  invFun x := ⟨position (dual x.val),pos_strict _,by
    rw [← comp_size (pos_strict (dual x.val)),comp_pos,dual_dual,x.property]
    exact (labels_sum l).symm⟩
  left_inv u := by
    apply Subtype.ext
    change position (dual (dual (complement u.property.1))) = u.val
    rw [dual_dual,pos_comp]
  right_inv x := by
    apply Subtype.ext
    change dual (complement (pos_strict (dual x.val))) = x.val
    rw [comp_pos,dual_dual]

end ThreePlane.Compute.LR.Slice
