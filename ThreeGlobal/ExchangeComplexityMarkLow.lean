module

public import ThreeGlobal.ExchangeComplexityMark
public import ThreeGlobal.ExchangePieriProjective

/-!
# Two solutions in the common marked subspace

On each arm the composite injects the marked part of a solution
into its central plane. Intersect each central plane with the
common marked subspace. The sum of these intersections has
codimension at most twice the total cost in the original span.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Place Module Matrix

variable {ι K L : Type} [Fintype ι] [Field K] [Field L] [Algebra K L]
    {k m n : ℕ} {p : ι → Fin k → ℕ} {ar : ι → Arrows n L}

/-- Each solution loses at most the sum of the marked row costs on
intersection with the common subspace. The two losses bound the pair. -/
theorem pair_common (s : Shape p n m) (q : Problem K ar (ranks (heights s) k))
    (X Y : Fiber ar (ranks (heights s) k)) (j : ι → Fin k) :
    2 * (k : ℤ) ≤ rk (X.val ⊓ Y.val) none +
      (finrank L (commonSub ar (fun i => mark s i (j i))) : ℤ) +
      2 * (∑ i, ((k : ℤ) - 1 - (j i).val)) := by
  have inj (i : ι) (t : Fin (n+1)) : Function.Injective ((ar i).comp t).mulVecLin := by
    induction t using Fin.reverseInduction with
    | last =>
      rw [Arrows.comp_last]
      exact Saturate.arrow_inj q.free (i,none)
    | cast t ih =>
      rw [Arrows.comp_castSucc,mulVecLin_mul]
      exact ih.comp (Saturate.arrow_inj q.free (i,some t))
  let b := fun i => mark s i (j i)
  let A := fun i => ((ar i).comp (b i)).mulVecLin.range
  let T := commonSub ar b
  let c := fun i => k - 1 - (j i).val
  let W (P : Fiber ar (ranks (heights s) k)) : Submodule L (Fin n → L) := P.val none
  have one (P : Fiber ar (ranks (heights s) k)) :
      k ≤ finrank L ↥(W P ⊓ T) + ∑ i, c i := by
    have dim : finrank L (W P) = k := Int.ofNat_inj.mp (congrFun P.property.2 none)
    have bound (i : ι) : finrank L (W P) ≤ finrank L ↥(W P ⊓ A i) + c i := by
      let U : Submodule L (Fin (b i).val → L) := P.val (some (i,b i))
      let f := ((ar i).comp (b i)).mulVecLin
      have le : U.map f ≤ W P ⊓ A i := by
        refine le_inf (Submodule.map_le_iff_le_comap.mpr
          (Saturate.larger P.property.1 (some (i,b i)))) ?_
        rintro _ ⟨x,_,rfl⟩
        exact ⟨x,rfl⟩
      have rank : finrank L U = (j i).val + 1 := by
        have e : finrank L U = heights s i (b i) :=
          Int.ofNat_inj.mp (congrFun P.property.2 (some (i,b i)))
        exact e.trans (count_mark (mark_strict s i) (j i))
      have h := Submodule.finrank_mono le
      rw [← (Submodule.equivMapOfInjective f (inj i (b i)) U).finrank_eq,rank] at h
      dsimp only [c]
      omega
    exact dim.symm.le.trans (Pieri.common_bound (W P) A c Finset.univ (fun i _ => bound i))
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (W X ⊓ T) (W Y ⊓ T)
  have join := Submodule.finrank_mono
    (show (W X ⊓ T) ⊔ (W Y ⊓ T) ≤ T from sup_le inf_le_right inf_le_right)
  have meet := Submodule.finrank_mono
    (show (W X ⊓ T) ⊓ (W Y ⊓ T) ≤ W X ⊓ W Y from
      inf_le_inf inf_le_left inf_le_left)
  have cast : ∑ i, ((k : ℤ) - 1 - (j i).val) = ((∑ i, c i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [c]
    omega
  rw [cast]
  change 2 * (k : ℤ) ≤ (finrank L ↥(W X ⊓ W Y) : ℤ) +
    (finrank L T : ℤ) + 2 * ((∑ i, c i : ℕ) : ℤ)
  have hx := one X
  have hy := one Y
  omega

end ThreePlane.Compute.LR.Separation
