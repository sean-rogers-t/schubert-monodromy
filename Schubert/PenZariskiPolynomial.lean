module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # Principal neighborhoods for linear families of frame matrices -/

noncomputable section
namespace Schubert.PenZariski
open Module MvPolynomial

variable {K I J : Type} [Field K] [Fintype J]

/-- A linear change of variables pulls back polynomial tests. -/
theorem pull_linear (T : (J → K) →ₗ[K] (I → K)) (p : MvPolynomial I K) :
    ∃ q : MvPolynomial J K, ∀ z, aeval z q = aeval (T z) p := by
  classical
  let b := Pi.basisFun K J
  let f (i) : MvPolynomial J K := ∑ j, X j * C (T (b j) i)
  refine ⟨aeval f p,fun z => ?_⟩
  rw [comp_aeval_apply]
  congr 2
  funext i
  have eq : (∑ j, z j • b j) = z := by simpa only [b,Pi.basisFun_repr] using b.sum_repr z
  have h := congrArg (fun x => T x i) eq
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simp [f,h]

private theorem pull_det [Fintype I] [DecidableEq I] (T : (J → K) →ₗ[K] Matrix I I K) :
    ∃ q : MvPolynomial J K, ∀ z, aeval z q = (T z).det := by
  classical
  let b := Pi.basisFun K J
  let A : Matrix I I (MvPolynomial J K) :=
    Matrix.of fun i l => ∑ j, X j * C (T (b j) i l)
  refine ⟨A.det,fun z => ?_⟩
  rw [AlgHom.map_det]
  congr 1
  ext i l
  have eq : (∑ j, z j • b j) = z := by simpa only [b,Pi.basisFun_repr] using b.sum_repr z
  have h := congrArg (fun x => T x i l) eq
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
  change aeval z (A i l) = _
  simp [A,h]

/-- Full column rank at a point persists on a principal open around it.
Choose a left inverse there and test the determinant of its composite. -/
theorem rank_open {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (L : (J → K) →ₗ[K] (W →ₗ[K] V)) (x : J → K) (hx : Function.Injective (L x)) :
    ∃ p : MvPolynomial J K, aeval x p ≠ 0 ∧
      ∀ z, aeval z p ≠ 0 → Function.Injective (L z) := by
  obtain ⟨s,hs⟩ := (L x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let N : (J → K) →ₗ[K] (W →ₗ[K] W) :=
    { toFun z := s.comp (L z)
      map_add' := by intros; rw [map_add,LinearMap.comp_add]
      map_smul' := by intros; rw [map_smul,LinearMap.comp_smul]; rfl }
  let b := finBasis K W
  obtain ⟨p,hp⟩ := pull_det ((LinearMap.toMatrix b b).toLinearMap.comp N)
  have eval (z) : aeval z p = LinearMap.det (N z) :=
    (hp z).trans (LinearMap.det_toMatrix b (N z))
  refine ⟨p,by rw [eval,show N x = _ from hs,LinearMap.det_id]; exact one_ne_zero,?_⟩
  intro z hz
  have hi : Function.Injective (N z) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra ne
    exact hz ((eval z).trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ne))
  exact fun _ _ eq => hi (congrArg s eq)

end Schubert.PenZariski
