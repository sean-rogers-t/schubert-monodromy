module

public import ThreeGlobal.ProfileJacobianMinor
public import ThreeGlobal.ProfileEntries
import Mathlib.Tactic.Abel

/-!
# A first-order certificate for families of flag matrices

A polynomial change of independent input entries with identity linear
part gives algebraically independent output entries. We use the full
Jacobian minor at the origin, including for empty sets of variables.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Tile

open Matrix MvPolynomial

variable {K ι : Type} [Field K] {n : ℕ}

abbrev Coord (ι : Type) (n : ℕ) := ι × Fin n × Fin n
abbrev R (K ι : Type) [Field K] (n : ℕ) := MvPolynomial (Coord ι n) K
abbrev Mat (A : Type) (n : ℕ) := Matrix (Fin n) (Fin n) A

def input (K : Type) [Field K] (i : ι) : Mat (R K ι n) n :=
  Matrix.of fun r c => X (i,c,r)

def origin (M : Mat (R K ι n) n) : Mat K n := M.map constantCoeff

def jet (t : Coord ι n) (M : Mat (R K ι n) n) : Mat K n :=
  M.map (fun p => constantCoeff (pderiv t p))

theorem origin_mul (M N : Mat (R K ι n) n) :
    origin (M * N) = origin M * origin N := Matrix.map_mul

theorem origin_add (M N : Mat (R K ι n) n) :
    origin (M + N) = origin M + origin N := by
  ext i j
  simp [origin]

theorem origin_one : origin (1 : Mat (R K ι n) n) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem jet_add (t : Coord ι n) (M N : Mat (R K ι n) n) :
    jet t (M + N) = jet t M + jet t N := by
  ext i j
  simp [jet]

theorem jet_mul (t : Coord ι n) (M N : Mat (R K ι n) n) :
    jet t (M * N) = jet t M * origin N + origin M * jet t N := by
  ext i j
  simp only [jet, origin, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, map_mul, map_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem jet_one (t : Coord ι n) : jet t (1 : Mat (R K ι n) n) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [jet,h]

def outputs (Y : ι → Mat (R K ι n) n) (t : Coord ι n) : R K ι n :=
  Y t.1 t.2.2 t.2.1

theorem independent_of_jet [CharZero K] [Fintype ι]
    {Y : ι → Mat (R K ι n) n} (h : ∀ t i, jet t (Y i) = jet t (input K i)) :
    AlgebraicIndependent K (outputs Y) := by
  classical
  rw [algebraicIndependent_iff_jacobianMinor]
  refine ⟨id, ?_⟩
  have he : constantCoeff.mapMatrix
      (Matrix.of fun i j => pderiv (id j) (outputs Y i)) = 1 := by
    ext i j
    change jet j (Y i.1) i.2.2 i.2.1 = _
    rw [h]
    change constantCoeff (pderiv j (X (R := K) i)) = _
    by_cases hij : i = j
    · subst i
      simp
    rw [pderiv_X_of_ne hij, map_zero, Matrix.one_apply, ite_eq_right hij]
  intro hz
  have hh := congrArg constantCoeff hz
  rw [jacobianMinor,RingHom.map_det,he,Matrix.det_one,map_zero] at hh
  exact one_ne_zero hh

end ThreePlane.Profile.Tile
