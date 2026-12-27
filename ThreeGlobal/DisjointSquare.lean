module

public import ThreeGlobal.DisjointOne
public import ThreeGlobal.DisjointShape
public import ThreeGlobal.ProfileCentral

/-!
# Disjoint solutions in a square Grassmannian

For every family with a nonempty generic fiber on Gr(k,2k),
disjoint solutions exist exactly when every input partition fits the
staircase (k-1,k-2,...,0). This includes k=0 with the evident convention.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair
open ThreePlane.Cover ThreePlane.Place MvPolynomial

variable {ι K E L : Type} [Field K] [Field E] [Field L] [Algebra K L] [Algebra K E]
    {n k m : ℕ} {h : ι → Fin (n+1) → ℕ} {a : ι → Fin k → ℕ}

namespace Motion

/-- Absorb the determinant into the sparse entries, to use the
polynomial chart with adjugates. -/
private theorem realize (f : Feasible h k (fun _ => 0)) (g : Bases ι n L)
    (M : Motions ι n L) (hs : Supported (joint h k) M)
    (hi : AlgebraicIndependent K (values (act g M))) :
    FreeOccurrence K h k (fun _ => 0) := by
  let T : Motions ι n L := fun b => (g (armSource b)).val.det⁻¹ • M b
  let y : Vars ι n → L := Sum.elim (fun t => (g t.1).val t.2.1 t.2.2) (values T)
  have hy (v) : vertexMatrix y v = (g v).val := rfl
  have hu (v) : IsUnit (vertexMatrix y v) := (g v).isUnit
  obtain ⟨z,hz,he⟩ := pair_of_specialization f y hu
  have ht (b) : sparseMatrix h k (fun _ => 0) y b = T b := by
    ext i j
    change (if Allowed h k (fun _ => 0) ⟨b,i,j⟩ then T b i j else 0) = T b i j
    split
    · rfl
    next hn =>
      have hzero : M b i j = 0 := by_contra fun hv => hn (hs b i j hv)
      rw [show T b = (g (armSource b)).val.det⁻¹ • M b from rfl,
        Matrix.smul_apply, hzero, smul_zero]
  have hact (b) : z.matrixAt b = act g M b := by
    rw [he, sweepMatrix, hy, hy, ht]
    have he' := sweep_pull (g (armSource b)) (g (armTarget b)) (act g M b)
    rw [pullMatrix, Matrix.mul_assoc _ (act g M b), act_eq, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul] at he'
    exact he'
  refine ⟨L,inferInstance,inferInstance,z,?_,hz⟩
  have hr : entries z.ar = values (act g M) := by
    funext t
    rw [entries,matrixOf_pair,hact]
    rfl
  rwa [hr]

theorem disjoint_free [CharZero K] [Fintype ι]
    (z : ChainPair h k E) (ha : AlgebraicIndependent K (entries z.ar))
    (f : Feasible h k (fun _ => 0)) (hn : n = k + k)
    (hm : ∀ b : ArmArrow ι n, armRank h k (armSource b) ≤ armRank h k (armTarget b)) :
    FreeOccurrence K h k (fun _ => 0) := by
  let R := MvPolynomial (Vars ι n) K
  let F := FractionRing R
  let w := IsScalarTower.toAlgHom K R F
  have hinj : Function.Injective w := IsFractionRing.injective R F
  let x : Vars ι n → F := w ∘ X
  have hi : AlgebraicIndependent K x := free_variables _ _
  have hu (v) : IsUnit (vertexMatrix x v) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (w.toRingHom.mapMatrix (vertexMatrix X v)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun hz => vertexMatrix_det_ne_zero K v (hinj (hz.trans (map_zero w).symm))
  let g : Bases ι n F := fun v => (hu v).unit
  have hg (v) : (g v).val = vertexMatrix x v := (hu v).unit_spec
  apply realize f g _ (supported _ x)
  exact independent_of_regular hi hg (combine x (loose_regular hi hg z ha f hn hm))

end Motion

variable [Fintype ι] [CharZero K]

/-- For rectangular problems disjointness forces the row bounds. -/
theorem feasible_of_disjoint (s : Shape a n m)
    (P Q : ↥(solutions (geometricCell K ι n) a m)) (hd : Disjoint P.val Q.val) :
    Feasible (heights s) k (fun _ => 0) := by
  have ht : Test K (heights s) k (fun _ => 0) := by
    apply (test_iff K s _).mpr
    refine ⟨P,Q,?_⟩
    unfold profile ordinary
    rw [hd.eq_bot]

    funext v
    rcases v with _|⟨i,t⟩
    · simp [expandMarks]
    rw [expandMarks]
    split
    · rfl
    · dsimp
      rw [bot_inf_eq]
      simp
  exact ht.1

/-- Exact criterion on the square for a nonempty problem. -/
theorem disjoint_iff_staircase (s : Shape a n k)
    (p : ∃ P, Solution (geometricCell K ι n) a k P) :
    (∃ P Q : ↥(solutions (geometricCell K ι n) a k), Disjoint P.val Q.val) ↔
      ∀ i j, a i j + (j.val + 1) ≤ k := by
  constructor
  · rintro ⟨P,Q,h⟩
    exact (feasible_zero_iff_staircase s).mp (feasible_of_disjoint s P Q h)
  intro stair
  obtain ⟨f,hn,hm⟩ := disjoint_shape s stair
  obtain ⟨P,hp⟩ := p
  let T : ↥(solutions (geometricCell K ι n) a k) := ⟨P,hp⟩
  obtain ⟨E,_,_,z,ha,_⟩ :=
    (free_occurrence_iff K s _).mpr ⟨T,T,rfl⟩
  obtain ⟨U,V,he⟩ := (free_occurrence_iff K s _).mp (Motion.disjoint_free z ha f hn hm)
  refine ⟨U,V,disjoint_iff.mpr ?_⟩
  have hz : finrank (Generic K ι n) ↥(U.val ⊓ V.val) = 0 := (congrFun he none).symm
  exact Submodule.finrank_eq_zero.mp hz

end ThreePlane.Profile
