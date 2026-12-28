module

public import ThreeGlobal.ExchangeLocalSupport
public import ThreeGlobal.ExchangeLRSliceIndex
public import ThreeGlobal.ExchangeLRSaturateLift

/-!
# Compressing weakly increasing arm dimensions

A required intersection u at a flag step v bounds every earlier pivot.
Taking the largest resulting lower bound for each partition row includes
repeated steps, skipped ranks, and the case of no positive conditions.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Inside

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR

variable {ι : Type} {n : ℕ}

def Increasing (v : VectorZ ι n) : Prop :=
  ∀ b : ArmArrow ι n, v (armSource b) ≤ v (armTarget b)

def Valid (v z : VectorZ ι n) : Prop :=
  (∀ t, 0 ≤ z t ∧ z t ≤ v t) ∧ Increasing z

instance [Fintype ι] (v z : VectorZ ι n) : Decidable (Valid v z) := by
  unfold Valid Increasing
  infer_instance

def height (z : VectorZ ι n) := (z none).toNat

def width (v z : VectorZ ι n) := height v - height z

def boundAt (v z : VectorZ ι n) (i : ι) (j : Fin (height z)) (t : Fin (n+1)) :=
  let u := some (i,t)
  if j.val < (z u).toNat then width v z + (z u).toNat - (v u).toNat else 0

def compress (v z : VectorZ ι n) (i : ι) (j : Fin (height z)) : ℕ :=
  Finset.univ.sup (boundAt v z i j)

variable {v z : VectorZ ι n}

theorem Increasing.center (h : Increasing v) (i : ι) (t : Fin (n+1)) :
    v (some (i,t)) ≤ v none := by
  induction t using Fin.reverseInduction with
  | last => exact h (i,none)
  | cast j ih => exact le_trans (h (i,some j)) ih

theorem Valid.box (h : Valid v z) : height v = height z + width v z := by
  have := h.1 none
  unfold width height
  omega

theorem Valid.fits (h : Valid v z) :
    Slice.Inside (compress v z) (height v) (width v z) := by
  refine ⟨h.box,?_,?_⟩
  · intro i j l hj
    apply Finset.sup_le
    intro t ht
    apply le_trans _ (Finset.le_sup (f := boundAt v z i j) ht)
    unfold boundAt
    dsimp only
    split <;> split <;> omega
  intro i j
  apply Finset.sup_le
  intro t _
  have := h.1 (some (i,t))
  dsimp only [boundAt]
  split <;> omega

theorem compress_le (v z : VectorZ ι n) (i : ι) (j : Fin (height z)) (t : Fin (n+1))
    (e : j.val < (z (some (i,t))).toNat) :
    width v z + (z (some (i,t))).toNat - (v (some (i,t))).toNat ≤ compress v z i j := by
  have h : boundAt v z i j t ≤ compress v z i j := Finset.le_sup (Finset.mem_univ t)
  simpa only [boundAt,ite_eq_left e] using h

theorem witness (v z : VectorZ ι n) (i : ι) (j : Fin (height z))
    (pos : 0 < compress v z i j) :
    ∃ t : Fin (n+1), j.val < (z (some (i,t))).toNat ∧
      compress v z i j = width v z + (z (some (i,t))).toNat - (v (some (i,t))).toNat := by
  obtain ⟨t,_,e⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n+1)))
    Finset.univ_nonempty (boundAt v z i j)
  change compress v z i j = boundAt v z i j t at e
  refine ⟨t,?_⟩
  dsimp only [boundAt] at e
  split at e
  next h => exact ⟨h,e⟩
  omega

end ThreePlane.Exchange.Algorithm.Inside
