module

public import ThreeGlobal.ExchangeComplexitySavingDegree
public import ThreeGlobal.ExchangeComplexityClear

/-!
# A strict improvement in every rank at least four

Optional supplement. For k ≥ 4 and b ≥ k take m = 2b−1. Two rectangles
have width b and heights 2 and k−2. The other k(b−1) inputs are single
boxes. The independent row bound fails to reject center two. The
distinct-row bound excludes every center required by the symmetry test.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving.Example

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place
open Product Product.Atlas Product.Atlas.Family

variable {k m a b h : ℕ}

private theorem sum_labels (l : List (Product.Part k m)) (f : (Fin k → ℕ) → ℕ) :
    (∑ i, f (Product.labels l i)) = (l.map fun x => f (get x)).sum := by
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
  rfl

/-- Failure of the separate rebate test at center two. -/
theorem independent (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) :
    ¬Separation.Reject (Product.labels (exampleList k m b)) m 2 := by
  unfold Separation.Reject saving
  rw [sum_labels _ (fun v => ∑ j, rebate v 2 j)]
  simp only [exampleList,factors,List.map_append,List.sum_append,List.map_cons,
    List.sum_cons,List.map_nil,List.sum_nil,add_zero]
  apply not_lt_of_ge
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.add_le_add (rectangle_rebate hb (by omega) (h := 2) le_rfl (by omega))
    (rectangle_rebate hb (by omega) (h := k-2) (by omega) (by omega)))
  omega

theorem joint (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) (lo : 2 ≤ a) (hi : a < k) :
    Saving.Reject (Product.labels (exampleList k m b)) m a := by
  unfold Saving.Reject total
  rw [sum_labels _ (fun v => discount v a)]
  simp only [exampleList,factors,List.map_append,List.sum_append,List.map_cons,
    List.sum_cons,List.map_nil,List.sum_nil,List.map_replicate,List.sum_replicate,
    box_discount hi (show 0 < m by omega),smul_zero,add_zero,zero_add]
  apply lt_of_le_of_lt (Nat.add_le_add (rectangle_bound hi.le hb (by omega))
    (rectangle_bound hi.le hb (by omega)))
  rw [← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem gap (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) :
    Fast.orbitGap (exampleList k m b).length = 2 := by
  have n : 4*3 ≤ k*(m-b) := Nat.mul_le_mul hk (by omega)
  simp only [Fast.orbitGap,exampleList,factors,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  rw [ite_eq_right (by omega)]

theorem cleared (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) :
    Separation.clear (Product.labels (exampleList k m b)) m (exampleList k m b).length = true := by
  rw [Separation.clear,decide_eq_true_eq,gap hk hb hm]
  exact fun j lo _ => joint hk hb hm lo j.isLt

variable (K : Type) [Field K] [CharZero K]

theorem positive (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) :
    1 < genericDegree K (k+m) m (Product.labels (exampleList k m b)) := by
  have ar := area hk (show 0 < b by omega) (show b ≤ m by omega)
  have s := labels_shape ar
  have q : 2 ≤ Product.degree (exampleList k m b) := large hk (by omega)
  rw [Product.degree_correct,Product.top,ite_eq_left ar,← packet_degree ℚ s,packet_degree K s] at q
  exact q

/-- The two tests differ on a genuine positive-degree family. The
geometric and incidence actions both have the single symmetric level. -/
theorem distinction (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) :
    let l := exampleList k m b
    let p := Product.labels l
    let d := genericDegree K (k+m) m p
    Shape p (k+m) m ∧ 1 < d ∧
      (Fast.orbitGap l.length = 2 ∧ 2 + Fast.orbitGap l.length ≤ k ∧
        ¬Separation.Reject p m 2) ∧ Separation.clear p m l.length = true ∧
      Tower (geometricAction K (k+m) m p) [(d,1)] ∧
      Tower (incidenceAction K (k+m) m p) [(d,1)] := by
  intro l p d
  have s : Shape p (k+m) m := labels_shape (area hk (by omega) (by omega))
  have c : Separation.clear p m l.length = true := cleared hk hb hm
  have g : Fast.orbitGap l.length = 2 := gap hk hb hm
  have many : 1 < d := positive K hk hb hm
  exact ⟨s,many,⟨g,by omega,independent hk hb hm⟩,c,level s (by rw [Fintype.card_fin]; exact c) many⟩

end ThreePlane.Compute.LR.Separation.Saving.Example
