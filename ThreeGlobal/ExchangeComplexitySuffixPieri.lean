module

public import ThreeGlobal.ExchangeComplexityTicket

/-!
# Vertical Pieri support

Apply the three-factor rule to the transposed problem. A one-column
multiplier adds at most one box in each row.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {R B : ℕ} {x y z : Part R B}

theorem transposed_strip (lower : ∀ i, get x i ≤ get z i)
    (upper : ∀ i, get z i ≤ get x i + 1) :
    Horizontal R (transpose B (get x)) (transpose B (get (dual z))) := by
  constructor
  · intro r
    by_contra! h
    have cx := transpose_bound B (get x) r
    have cz := transpose_bound B (get (dual z)) r.rev
    let j : Fin R := ⟨R - transpose B (get (dual z)) r.rev,by omega⟩
    have val : j.val = R - transpose B (get (dual z)) r.rev := rfl
    have hx := (lt_transpose_iff (mono x) j r).mp (by omega)
    have hz := (lt_transpose_iff (mono (dual z)) j.rev r.rev).mp
      (by rw [Fin.val_rev]; omega)
    rw [get_dual,Fin.rev_rev,Fin.val_rev] at hz
    have := lower j
    omega
  intro r s rs
  by_contra! h
  let j : Fin R := ⟨transpose B (get x) r,by omega⟩
  have val : j.val = transpose B (get x) r := rfl
  have hx := mt (lt_transpose_iff (mono x) j r).mpr (by omega)
  have hz := mt (lt_transpose_iff (mono (dual z)) j.rev s.rev).mpr
    (by rw [Fin.val_rev]; omega)
  rw [get_dual,Fin.rev_rev,Fin.val_rev] at hz
  have := upper j
  omega

/-- The positive vertical-strip direction, including height zero. -/
theorem vertical (col : ∀ i, get y i ≤ 1) (area : size x + size y = size z)
    (lower : ∀ i, get x i ≤ get z i) (upper : ∀ i, get z i ≤ get x i + 1) :
    binary x y z = 1 := by
  let l := [dual z,x,y]
  have ar : (l.map size).sum = R*B := by
    have := size_dual_add z
    simp only [l,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    omega
  let i : Fin 3 := 1
  let j : Fin 3 := 0
  let t : Fin 3 := 2
  have other (a : Fin l.length) (hi : a ≠ i) (hj : a ≠ j) (ht : a ≠ t) :
      ∀ r, transpose B (labels l a) r = 0 := by
    have c : ∀ u : Fin 3, u ≠ 1 → u ≠ 0 → u ≠ 2 → False := by decide
    exact (c a hi hj ht).elim
  have row (r : Fin B) (hr : 0 < r.val) : transpose B (get y) r = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun a ha =>
      (not_lt.mpr ((col a).trans hr)) (Finset.mem_filter.mp ha).2)
  have s := labels_shape ar
  have e := Opposite.triple ℚ (transpose_shape s) (i := i) (j := j) (t := t)
    (by decide) (by decide) (by decide) row other
  change top l = _
  rw [top,ite_eq_left ar,genericDegree,dual_degree ℚ s.size s.rows s.bound]
  exact e.trans (ite_eq_left (transposed_strip lower upper))

end ThreePlane.Compute.LR.Product.Atlas.Suffix
