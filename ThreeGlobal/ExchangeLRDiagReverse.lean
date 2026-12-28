module

public import ThreeGlobal.ExchangeLRDiagRank
public import ThreeGlobal.ExchangeLRSliceIndex

/-!
# Reading the coordinate and reversed flags

Reversing both rows and columns converts lower echelon to upper
echelon. In either direction the actual pivots depend only on the
column space.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

open Matrix PairSystem Module Slice

variable {n k : ℕ} {p q : Fin k → Fin n} {X Y : Mat n k}

def mirror (X : Mat n k) : Mat n k := X.submatrix Fin.rev Fin.rev

theorem Lower.mirror_upper (h : Lower p X) : Upper (opp p) (mirror X) := by
  constructor
  · unfold Chart
    ext i j
    simp [mirror,opp,Matrix.one_apply,h.1.entry]
  intro i j lt
  exact h.2 _ _ (by
    have l := Fin.rev_lt_rev.mpr lt
    simpa only [opp,Fin.rev_rev] using l)

theorem reversed_unit (n : ℕ) : IsUnit (perm (Fin.revPerm (n := n))).det := by
  let P : Mat n n := perm Fin.revPerm
  have e : P * P = 1 := by
    ext i j
    change (P * perm (Fin.revPerm (n := n))) i j = _
    rw [mul_perm]
    by_cases h : i = j <;> simp [P,perm,Matrix.one_apply,h]
  apply isUnit_iff_ne_zero.mpr
  have h := congrArg Matrix.det e
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact left_ne_zero_of_mul (show P.det * P.det ≠ 0 by rw [h]; exact one_ne_zero)

theorem mirror_cols (X : Mat n k) : cols (perm Fin.revPerm * mirror X) = cols X := by
  have e : (perm Fin.revPerm * mirror X).col = X.col ∘ Fin.rev := by
    ext i j
    have he (a b : Fin n) : a = b.rev ↔ a.rev = b := Fin.rev_eq_iff.symm
    simp [Matrix.col_apply,Matrix.mul_apply,perm,mirror,he]
  rw [cols,cols,e,Set.range_comp,show Set.range (Fin.rev : Fin k → Fin k) = Set.univ from
    Set.range_eq_univ.mpr Fin.revPerm.surjective,Set.image_univ]

theorem coord_rank (mp : StrictMono p) (hu : Upper p X) (i : Fin k) (t : ℕ) :
    i.val + 1 ≤ finrank ℂ ↥(cols X ⊓ Slice.prefix (perm (Equiv.refl _)) t) ↔
      (p i).val < t := by
  have e : perm (Equiv.refl (Fin n)) = (1 : Mat n n) := by
    ext i j
    by_cases h : i = j <;> simp [perm,Matrix.one_apply,h]
  have u : IsUnit (1 : Mat n n).det := by rw [Matrix.det_one]; exact isUnit_one
  rw [e]
  have h := upper_rank u mp hu i t
  rwa [Matrix.one_mul] at h

theorem lower_rank (mp : StrictMono p) (hl : Lower p X) (i : Fin k) (t : ℕ) :
    i.val + 1 ≤ finrank ℂ ↥(cols X ⊓ Slice.prefix (perm Fin.revPerm) t) ↔
      (opp p i).val < t := by
  have h := upper_rank (reversed_unit n) (strict_opp mp) hl.mirror_upper i t
  rwa [mirror_cols] at h

theorem upper_unique (mp : StrictMono p) (mq : StrictMono q)
    (hx : Upper p X) (hy : Upper q Y) (e : cols X = cols Y) : p = q ∧ X = Y := by
  have hpq : p = q := by
    ext i
    have eq (t : ℕ) : (p i).val < t ↔ (q i).val < t := by
      rw [← coord_rank mp hx,← coord_rank mq hy,e]
    exact eq_of_forall_gt_iff eq
  subst q
  exact ⟨rfl,hx.1.unique hy.1 e⟩

theorem lower_unique (mp : StrictMono p) (mq : StrictMono q)
    (hx : Lower p X) (hy : Lower q Y) (e : cols X = cols Y) : p = q ∧ X = Y := by
  have hpq : opp p = opp q := by
    ext i
    have eq (t : ℕ) : (opp p i).val < t ↔ (opp q i).val < t := by
      rw [← lower_rank mp hx,← lower_rank mq hy,e]
    exact eq_of_forall_gt_iff eq
  have h : p = q := by simpa only [opp_opp] using congrArg opp hpq
  subst q
  exact ⟨rfl,hx.1.unique hy.1 e⟩

end ThreePlane.Compute.LR.Diag
