module

public import ThreeGlobal.ExchangeComplexitySavingRect
public import ThreeGlobal.ExchangeComplexityExactShift

/-!
# A positive-degree family in every rank at least four

Optional supplement. Two equal-width rectangles with complementary
heights can give a rectangle of full height. Finish with single boxes,
using two different orders for the second and third boxes.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving.Example

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place
open Product Product.Atlas Product.Atlas.Family

variable {k m a b h : ℕ}

def factors (k m b : ℕ) : List (Part k m) :=
  [rect k m 2 b, rect k m (k-2) b]

def exampleList (k m b : ℕ) :=
  List.replicate (k*(m-b)) (box k m) ++ factors k m b

theorem area (hk : 4 ≤ k) (hb : 0 < b) (hm : b ≤ m) :
    ((exampleList k m b).map size).sum = k*m := by
  simp only [exampleList,factors,List.map_append,List.sum_append,List.map_cons,
    List.sum_cons,List.map_nil,List.sum_nil,List.map_replicate,List.sum_replicate,
    box,rect_size (show 1 < k by omega) (show 1 ≤ m by omega),smul_eq_mul,
    rect_size (show 2 < k by omega) hm,rect_size (show k-2 < k by omega) hm]
  rw [Nat.add_zero,← Nat.add_mul,show 2+(k-2) = k by omega,one_mul,mul_one,
    ← Nat.mul_add,Nat.sub_add_cancel hm]

private theorem full_get (hm : b ≤ m) (i : Fin k) :
    get (rect k m k b) i = b := by
  rw [rect_get hm,ite_eq_left i.isLt]

private theorem joined (hk : 4 ≤ k) (hm : b ≤ m) :
    0 < product (factors k m b) (rect k m k b) := by
  let x := rect k m 2 b
  let y := rect k m (k-2) b
  let z := rect k m k b
  have eq : product (factors k m b) z = binary x (dual z) (dual y) := by
    change top [dual z,x,y] = top [dual (dual y),x,dual z]
    rw [dual_dual]
    exact top_perm (List.reverse_perm [dual z,x,y]).symm
  have dz : Det.base (dual z) = m-b := by
    rw [Det.base,dite_eq_left (show 0 < k by omega),get_dual]
    unfold z
    rw [full_get hm]
  have dy : m-b ≤ Det.base (dual y) := by
    rw [Det.base,dite_eq_left (show 0 < k by omega),get_dual]
    unfold y
    rw [rect_get hm]
    split <;> omega
  have ez : Det.drop (dual z) (m-b) = emptyPart k m := by
    apply get_injective
    funext i
    unfold z
    rw [Det.dropped,get_dual,full_get hm,Nat.sub_self]
    rfl
  have ey : Det.drop (dual y) (m-b) = x := by
    apply get_injective
    funext i
    unfold x y
    rw [Det.dropped,get_dual,rect_get hm,rect_get hm,Fin.val_rev]
    split_ifs <;> omega
  rw [eq,Det.remove dz.ge,ite_eq_left dy,ez,ey,binary_empty,ite_eq_left rfl]
  exact Nat.zero_lt_one

theorem large (hk : 4 ≤ k) (hm : b+2 ≤ m) : 2 ≤ Product.degree (exampleList k m b) := by
  let z := rect k m k b
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have iz : i.val = 0 := rfl
  have jz : j.val = 1 := rfl
  have ne : i ≠ j := by omega
  have can : Fits z i := by
    constructor
    · unfold z; rw [full_get (by omega)]; omega
    intro a lt
    omega
  let y := bump z i can
  have first : 0 < product (box k m :: factors k m b) y := by
    rw [split_one (Slice.factor k m)]
    apply Finset.sum_pos' fun _ _ => Nat.zero_le _
    exact ⟨z,Finset.mem_univ _,Nat.mul_pos (joined hk (by omega))
      (by unfold y; rw [one (by omega) (by omega)]; decide)⟩
  have ci : Fits y i := by
    constructor
    · unfold y z
      rw [raised,ite_eq_left rfl,full_get (by omega)]
      omega
    intro a lt
    omega
  have cj : Fits y j := by
    constructor
    · unfold y z
      rw [raised,ite_eq_right ne.symm,full_get (by omega)]
      omega
    intro a lt
    have e : a = i := Fin.ext (by omega)
    unfold y z
    rw [raised,ite_eq_right ne.symm,raised,ite_eq_left e,full_get (by omega)]
    first | omega | (rw [full_get (by omega)]; omega)
  have two := diamond (by omega) (by omega) ci cj ne first
  have n : 3 ≤ k*(m-b) := le_trans (by decide : 3 ≤ 4*2)
    (Nat.mul_le_mul hk (by omega))
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le n
  rw [exampleList,ht,Nat.add_comm 3 t,List.replicate_add,List.append_assoc]
  change 2 ≤ Product.degree (List.replicate t (box k m) ++
    (box k m :: box k m :: box k m :: factors k m b))
  refine Product.Atlas.Family.finish (by omega) (by omega) t ?_ two
  have sz : size z = k*b := by
    simp only [size,z,full_get (show b ≤ m by omega),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
  unfold y
  rw [size_bump,size_bump,size_bump,sz]
  have room : k*(m-b) + k*b = k*m := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  omega

end ThreePlane.Compute.LR.Separation.Saving.Example
