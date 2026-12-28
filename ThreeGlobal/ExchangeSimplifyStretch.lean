module

public import ThreeGlobal.ExchangeSimplifyCommonAction

/-!
# Asymmetric four-rectangle extensions in odd extra height

Add one row to exactly one of each of the two pairs of new rectangles.
These two rows and the last zeros elsewhere force a common line.
Deleting them recovers the ordinary four-rectangle extension, so every
positive tower can also be enlarged with the asymmetric construction.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Frame ThreePlane.Compute Algorithm.Extension Common

variable {k m j w : ℕ} {l : Partitions} {xs : Levels}

def stretch (k m j w : ℕ) (l : Partitions) : Partitions :=
  List.replicate (j+1) (m+w) :: List.replicate j (m+w) ::
    List.replicate (k+j+1) w :: List.replicate (k+j) w :: l

theorem stretch_valid (v : ValidInput k m l) (j w : ℕ) :
    ValidInput (k+(j+j)+1) (m+(w+w)) (stretch k m j w l) := by
  refine ⟨fun p hp => ?_,?_⟩
  · simp only [stretch,List.mem_cons] at hp
    rcases hp with rfl|rfl|rfl|rfl|hp
    · simp [List.mem_replicate,List.pairwise_replicate]; omega
    · simp [List.mem_replicate,List.pairwise_replicate]; omega
    · simp [List.mem_replicate,List.pairwise_replicate]; omega
    · simp [List.mem_replicate,List.pairwise_replicate]; omega
    obtain ⟨ht,hb,hs⟩ := v.1 p hp
    refine ⟨by omega,fun t mem => ?_,hs⟩
    have := hb t mem
    omega
  simp only [stretch,List.map_cons,List.sum_cons,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,v.2]
  ring

def picks (k j d : ℕ) : Fin (d+4) → Fin (k+(j+j)+1) :=
  Fin.cons ⟨j,by omega⟩ (Fin.cons (Fin.last _) (Fin.cons ⟨k+j,by omega⟩
    (Fin.cons (Fin.last _) (fun _ => Fin.last _))))

theorem stretch_balanced (v : ValidInput k m l) (j w : ℕ) :
    Common.Balanced (rows (k+(j+j)+1) (stretch k m j w l)) (m+(w+w)) (picks k j l.length) := by
  have tail (i : Fin l.length) : rows (k+(j+j)+1) (stretch k m j w l)
      i.succ.succ.succ.succ (Fin.last _) = 0 := by
    change (l.get i)[k+(j+j)]?.getD 0 = 0
    have := (v.1 _ (l.get_mem i)).1
    rw [List.getElem?_eq_none (by omega)]; rfl
  constructor
  · change (∑ i : Fin (l.length+4), (k+(j+j) - (picks k j l.length i).val)) = _
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [picks,Fin.cons_zero,Fin.cons_succ,Fin.val_last,Nat.sub_self,
      Finset.sum_const_zero]
    omega
  change (∑ i : Fin (l.length+4), rows (k+(j+j)+1) (stretch k m j w l) i
    (picks k j l.length i)) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [picks,Fin.cons_zero,Fin.cons_succ,tail,Finset.sum_const_zero]
  change (List.replicate (j+1) (m+w))[j]?.getD 0 +
    ((List.replicate j (m+w))[k+(j+j)]?.getD 0 +
    ((List.replicate (k+j+1) w)[k+j]?.getD 0 +
    ((List.replicate (k+j) w)[k+(j+j)]?.getD 0 + 0))) = _
  simp only [List.getElem?_replicate]
  split_ifs <;> simp only [Option.getD] <;> omega

private theorem cut_rectangle {t : ℕ} (p : Fin (t+1)) (u : ℕ) (i : Fin t) :
    (List.replicate (p.val+1) u)[(p.succAbove i).val]?.getD 0 =
      (List.replicate p.val u)[i.val]?.getD 0 := by
  by_cases le : i.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ le,Fin.val_castSucc]
    have : i.val < p.val := le
    simp [this,Nat.lt_succ_of_lt this]
  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt le),Fin.val_succ]
  simp [List.getElem?_replicate]

theorem stretch_erase (k m j w : ℕ) (l : Partitions) :
    erase (rows (k+(j+j)+1) (stretch k m j w l)) (picks k j l.length) =
      rows (k+(j+j)) (added k m j w l) := by
  funext i u
  have same (t : Fin (l.length+4)) (sel : picks k j l.length t = Fin.last _)
      (part : (stretch k m j w l).get t = (added k m j w l).get t) :
      erase (rows (k+(j+j)+1) (stretch k m j w l)) (picks k j l.length) t u =
        rows (k+(j+j)) (added k m j w l) t u := by
    change rows (k+(j+j)+1) (stretch k m j w l) t ((picks k j l.length t).succAbove u) = _
    rw [sel,Fin.succAbove_last]
    exact congrArg (fun v : List ℕ => v[u.val]?.getD 0) part
  change Fin (l.length+4) at i
  cases i using Fin.cases with
  | zero => exact cut_rectangle (t := k+(j+j)) ⟨j,by omega⟩ (m+w) u
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      exact same _ rfl rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => exact cut_rectangle (t := k+(j+j)) ⟨k+j,by omega⟩ w u
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          exact same _ rfl rfl
        | succ i =>
          exact same _ rfl rfl

theorem stretch_eq (v : ValidInput k m l) (j w : ℕ) :
    Compute.classify (k+(j+j)+1) (m+(w+w)) (stretch k m j w l) =
      Compute.classify (k+(j+j)) (m+(w+w)) (added k m j w l) := by
  have e := classify_rows (stretch_valid v j w) (stretch_balanced v j w)
  rw [stretch_erase] at e
  have u := valid_added v j w
  exact e.symm.trans ((classify_write ((validInput_iff ..).mp u).2).trans (classify_valid u).symm)

theorem classify_stretch {d : ℕ} (h : Compute.classify k m l = .positive d xs)
    (lo : 1 ≤ j) (hi : 1 ≤ w) :
    Compute.classify (k+(j+j)+1) (m+(w+w)) (stretch k m j w l) =
      .positive (d*(j+w).choose (min j w)) (xs ++ [(j+w,min j w)]) := by
  have v := ((classify_positive ℚ ..).mp h).1
  exact (stretch_eq v j w).trans (classify_added h lo hi)

end ThreePlane.Exchange.Simplify
