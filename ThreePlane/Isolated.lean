module

public import ThreePlane.Divisor
public import ThreePlane.Recenter
public import ThreePlane.Isolation

/-!
Finiteness of noncritical solution planes per chart. All solutions
in that chart are evaluated on the same finite-type polynomial quotient,
even though the space H depends on the solution.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module Affine LocalLength

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)} [Fintype ι]

def regularChart (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (f : (Fin n → L) →ₗ[L] (Fin k → L)) :=
  {P | Solution g a m P ∧ ¬Critical P (steps g a m) ∧ Function.Injective (f.domRestrict P)}

theorem regularChart_finite (p : Shape a n m) (d : Divisorial K g)
    (f : (Fin n → L) →ₗ[L] (Fin k → L)) : (regularChart g a m f).Finite := by
  classical
  by_cases h : (regularChart g a m f).Nonempty
  · obtain ⟨H, hh⟩ := h
    let S := regularChart g a m f
    let s : SectionAt f H := sectionAt f H (by simpa using hh.1.1) hh.2.2
    let t (P : S) : SectionAt f P.val :=
      sectionAt f P.val (by simpa using P.property.1.1) P.property.2.2
    let b := Module.finBasis L (Dual L (Fin n → L))
    let c := Module.finBasis L H
    let U := Solution.subspaces g a m
    let r := Solution.bound (ι := ι) k
    let R := RingOf b c s.proj U r
    let e (P : S) : R →ₐ[L] L := s.atPlane (t P) b c U r P.property.1.rank_bound
    have he (P : S) : ∀ u, First (e P) u → u = 0 := by
      let C : PlaneChart (e P) P.val := s.recentered (t P) b c U r P.property.1.rank_bound
      have heq : Equations g a m C :=
        fun i j => s.recentered_rank (t P) b c U r P.property.1.rank_bound (i,j)
      intro u hu
      by_contra hn
      obtain ⟨X, hx⟩ := C.realizes u
      exact P.property.2.1 ⟨X, heq.critical p d P.property.1 hx hu hn⟩
    have hinj : Function.Injective e := by
      intro P Q hPQ
      have hle : P.val ≤ Q.val := s.atPlane_le (t P) b c U r (t Q) P.property.1.rank_bound
        Q.property.1.rank_bound hPQ
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_le hle
        (Q.property.1.1.trans P.property.1.1.symm).le)
    let T := {π : R →ₐ[L] L | ∀ u, First π u → u = 0}
    let _ : Finite T := Set.finite_coe_iff.mpr (finite_no_first (A := R) (F := L))
    apply Set.finite_coe_iff.mp
    exact Finite.of_injective (fun P : S => (⟨e P, he P⟩ : T))
      (fun _ _ heq => hinj (congrArg Subtype.val heq))
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  exact Set.finite_empty

end ThreePlane.Frame
