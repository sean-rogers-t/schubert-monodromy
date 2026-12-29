module

public import ThreeGlobal.ExchangeComplexitySuffixArm

/-!
# A lower bound for the actual meeting menu at center two

A final list of arms with the rank profile of (2^{K−3}) supplies the
tickets needed for the suffix estimate. The hypothesis only specifies
the center and these last arm ranks. Actual invocation of this trial by
the top-level solver is a separate requirement.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Algorithm
open DP (meetings)

variable {ι : Type} {K m : ℕ} {r : VectorZ ι (K+m)} {i : ι}

theorem right_dimensions (center : r none = K) :
    (meetings r).second.height 2 = K-2 ∧ (meetings r).second.width 2 = m-(K-2) := by
  simp only [meetings,DP.Spec.width,DP.Spec.height,dims,armDim,Pi.sub_apply,center]
  omega

theorem centers (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m) :
    (meetings r).first.center 2 ∧ (meetings r).second.center 2 := by
  simp only [DP.Spec.center,meetings,dims,armDim,Pi.sub_apply,center]
  omega

/-- At the selected jumps, every positive rank is as far right as possible. -/
theorem left_shape (center : r none = K) (hk : 4 ≤ K)
    (shape : ∀ j, r (some (i,j)) = wall K m j.val) :
    (meetings r).first.shape 2 i (lastTwo K m) = emptyPart _ _ := by
  unfold DP.Spec.shape
  dsimp only
  split
  · apply get_injective
    funext a
    change Inside.compress r (DP.column (meetings r).first.rule 2 (lastTwo K m)) i a = 0
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro j _
    simp only [Inside.boundAt,Inside.width,Inside.height,meetings,DP.column,
      DP.applyAt,DP.paste,shape,center,lastTwo,wall]
    split <;> omega
  rfl

private theorem grade_cap (hk : 4 ≤ K) (wide : K ≤ m)
    (a : ℕ) (j : Fin (K+m+1)) :
    (if a < (wall K m j.val - lastTwo K m j).toNat then
      m-(K-2) + (wall K m j.val - lastTwo K m j).toNat -
        ((j.val : ℤ) - wall K m j.val).toNat else 0) ≤
      if a+1 < K-2 then 1 else 0 := by
  unfold lastTwo wall
  split_ifs <;> omega

private theorem at_mark (hk : 4 ≤ K) (wide : K ≤ m) :
    let j : Fin (K+m+1) := ⟨K+m-5,by omega⟩
    (wall K m j.val - lastTwo K m j).toNat = K-3 ∧
      ((j.val : ℤ) - wall K m j.val).toNat = m-2 := by
  dsimp only [wall,lastTwo]
  omega

theorem compressed_right (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m)
    (shape : ∀ j, r (some (i,j)) = wall K m j.val)
    (a : Fin ((meetings r).second.height 2)) :
    let P := (meetings r).second
    Inside.compress P.ambient (DP.column P.rule 2 (lastTwo K m)) i a =
      if a.val+1 < P.height 2 then 1 else 0 := by
  let P := (meetings r).second
  let v := P.ambient
  let z := DP.column P.rule 2 (lastTwo K m)
  have wid : Inside.width v z = m-(K-2) := (right_dimensions center).2
  have zv (j : Fin (K+m+1)) :
      z (some (i,j)) = wall K m j.val - lastTwo K m j := by
    change r (some (i,j)) - lastTwo K m j = _
    rw [shape]
  have vv (j : Fin (K+m+1)) :
      v (some (i,j)) = (j.val : ℤ) - wall K m j.val := by
    change (j.val : ℤ) - r (some (i,j)) = _
    rw [shape]
  change Inside.compress v z i a = if a.val+1 < P.height 2 then 1 else 0
  have ht : P.height 2 = K-2 := (right_dimensions center).1
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    simp only [Inside.boundAt,wid,zv,vv]
    have u := grade_cap hk wide a.val j
    simp only [ht]
    exact u
  split
  next hi =>
    let j : Fin (K+m+1) := ⟨K+m-5,by omega⟩
    have mz : (z (some (i,j))).toNat = K-3 := by rw [zv]; exact (at_mark hk wide).1
    have mv : (v (some (i,j))).toNat = m-2 := by rw [vv]; exact (at_mark hk wide).2
    have h := Inside.compress_le v z i a j (by rw [mz]; omega)
    rw [wid,mz,mv] at h
    omega
  exact Nat.zero_le _

theorem right_shape (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m)
    (shape : ∀ j, r (some (i,j)) = wall K m j.val) :
    Column ((meetings r).second.shape 2 i (lastTwo K m)) := by
  have h := compressed_right center hk wide shape
  dsimp only at h
  unfold DP.Spec.shape
  dsimp only
  split
  · exact h
  next bad =>
    exfalso
    apply bad
    constructor
    · intro a b ab
      refine (h b).le.trans (le_trans ?_ (h a).ge)
      split_ifs <;> omega
    intro a
    apply (h a).le.trans
    have := (right_dimensions center).2
    split <;> omega

theorem meeting_offered (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m)
    {l : List ι} (shape : ∀ i ∈ l, ∀ j, r (some (i,j)) = wall K m j.val) :
    Offered ((meetings r).offered 2) l := by
  intro i hi
  have s := shape i hi
  refine ⟨(meetings r).ticket 2 i (lastTwo K m),?_,left_shape center hk s,
    right_shape center hk wide s⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨generated center hk wide s,
    decide_eq_true (accepted center hk wide s)⟩,rfl⟩

theorem meeting_bill [DecidableEq ι] {f : Fast.Cost.Fee} {t : ℕ}
    (r : VectorZ ι (K+m)) (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m)
    (pre l : List ι) (shape : ∀ i ∈ l, ∀ j, r (some (i,j)) = wall K m j.val)
    (hB : l.length ≤ m-(K-2)) (hf : ∀ {u v} (x y : Part u v), tests x y ≤ f x y)
    (room : 2*t ≤ l.length) :
    t * (t/(K-2)^2 + 1)^(2*((K-2)-1)) ≤ Packed.bill f ((meetings r).offered 2) (pre ++ l) := by
  obtain ⟨h,w⟩ := right_dimensions center
  have ge : 1 < (meetings r).second.height 2 := by omega
  have price := bill_lower ge _ pre l (hB.trans_eq w.symm)
    (meeting_offered center hk wide shape) (f := f) (fun x y => hf x y) room
  conv_lhs => rw [← h]
  exact price

end ThreePlane.Compute.LR.Product.Atlas.Suffix
