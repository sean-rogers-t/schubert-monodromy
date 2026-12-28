module

public import ThreeGlobal.ExchangeLRTight

/-!
# Score intervals with an offset for each label

In the upper cut the source is fixed. Subtract the contribution of
the entire complementary arm. The remaining target is bounded by the
trial height. The offset can vary across arms because the suffix is
fixed when counting the retained states.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Algorithm

variable {ι : Type} {n k m s t : ℕ}

section Count

variable [DecidableEq ι] {f : Trans k m} {g : Trans s t}
    {menu : Menu ι n k m s t} {l : List ι} {base : ι → ℤ} {width : ℤ}

theorem compute_shifted_range
    (h : ∀ i ∈ l, ∀ a ∈ menu i, base i ≤ a.score ∧ a.score ≤ base i + width)
    {S : State ι n k m s t} (hs : S ∈ compute f g menu l) :
    (l.map base).sum ≤ S.score ∧ S.score ≤ (l.map base).sum + l.length * width := by
  induction l generalizing S with
  | nil =>
    obtain rfl := List.mem_singleton.mp hs
    simp [initial]
  | cons i l ih =>
    change S ∈ extend f g menu i (compute f g menu l) at hs
    obtain ⟨a,ha,q⟩ := List.mem_flatMap.mp (kept hs)
    obtain ⟨p,hp,q⟩ := List.mem_flatMap.mp q
    obtain ⟨u,_,q⟩ := List.mem_flatMap.mp q
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp q
    obtain ⟨left,right⟩ := List.forall_mem_cons.mp h
    have := left a ha
    have := ih right hp
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,insert]
    omega

theorem compute_shifted_le (f : Trans k m) (g : Trans s t)
    (h : ∀ i ∈ l, ∀ a ∈ menu i, base i ≤ a.score ∧ a.score ≤ base i + width)
    (pos : 0 ≤ width) :
    (compute f g menu l).length ≤
      (l.length * width.toNat + 1) * (k+m).choose k * (s+t).choose s := by
  let b := (l.map base).sum
  let scores := Finset.Icc b (b + l.length * width)
  have card : scores.card = l.length * width.toNat + 1 := by
    rw [Int.card_Icc]
    have cast : ((l.length * width.toNat : ℕ) : ℤ) = l.length * width := by
      rw [Nat.cast_mul,Int.toNat_of_nonneg pos]
    omega
  rw [← card]
  exact count_codes _ _ (compute_nodup ..)
    fun _ hs => Finset.mem_Icc.mpr (compute_shifted_range h hs)

end Count

theorem armForm_sub_target (u v y : Arm n) (c b : ℤ) :
    armForm u (fun j => v j - y j) (c-b) = armForm u v c - armForm u y b := by
  simp only [summation_by_parts,mul_sub,Finset.sum_sub_distrib]
  ring

variable {r w : VectorZ ι n} {z : ℤ}

/-- Common lower endpoint for all the upper-cut tickets on arm i. -/
def upperBase (r w : VectorZ ι n) (i : ι) :=
  armForm (read w i) (read (dims ι n - r) i) (n - r none)

theorem upper_score_shifted (hw : 0 ≤ w ∧ Inside.Increasing w) (hz : r none ≤ z)
    {i : ι} {a : (upward r w).Slot z} (ha : a ∈ (upward r w).offered z i) :
    upperBase r w i ≤ a.score ∧
      a.score ≤ upperBase r w i + w none * (z - r none) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,_⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  let y : Arm n := fun j => x j - r (some (i,j))
  have hy (j : Fin (n+1)) : 0 ≤ y j ∧ y j ≤ z-r none := by
    refine ⟨(p.1 j).1,?_⟩
    induction j using Fin.reverseInduction with
    | last => exact p.2 none
    | cast j ih => exact le_trans (p.2 (some j)) ih
  have rise : Rising (read w i) (w none) :=
    ⟨hw.1 _,fun j => hw.2 (i,some j),hw.2 (i,none)⟩
  have bounds := armForm_range rise hy ⟨sub_nonneg.mpr hz,le_rfl⟩
  have eq : (upward r w).score z i x =
      upperBase r w i - armForm (read w i) y (z-r none) := by
    rw [upperBase,← armForm_sub_target]
    change armForm (read w i) (fun j => dims ι n (some (i,j)) - x j) ((n : ℤ)-z) = _
    congr 1
    · funext j
      dsimp only [read,Pi.sub_apply,y]
      ring
    ring
  change upperBase r w i ≤ (upward r w).score z i x ∧
    (upward r w).score z i x ≤ upperBase r w i + _
  rw [eq]
  omega

variable [DecidableEq ι]

theorem upper_compute_shifted (inc : Inside.Increasing (dims ι n - r))
    (hw : 0 ≤ w ∧ Inside.Increasing w) (hz : r none ≤ z ∧ z ≤ n) (l : List ι) :
    (compute Product.transition Product.transition ((upward r w).offered z) l).length ≤
      (l.length * (w none * (z-r none)).toNat + 1) *
        ((n : ℤ)-r none).toNat.choose (z-r none).toNat := by
  have lim := up_limits inc hw hz
  have e := compute_shifted_le Product.transition Product.transition
    (menu := (upward r w).offered z) (l := l) (base := upperBase r w)
    (fun _ _ _ ha => upper_score_shifted hw hz.1 ha)
    (mul_nonneg (hw.1 none) (sub_nonneg.mpr hz.1))
  rw [Spec.dimensions lim.first,Spec.dimensions lim.second] at e
  change _ ≤ _ * Nat.choose 0 0 at e
  rwa [Nat.choose_zero_right,Nat.mul_one] at e

end ThreePlane.Compute.LR.DP
