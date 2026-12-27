module

public import ThreeGlobal.ProfileSupportSweep

/-!
# Realizing the template by pairs of chains

In given vertex bases the two support planes prescribe a linear
subspace of arrow matrices. The polynomial formula covers every
point of the required profile, and each specialization with invertible
vertex matrices gives such a point.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix Module ThreePlane.Pair

variable {L ι : Type} [Field L] {n k : ℕ} {h : ι → Fin (n+1) → ℕ}
    {d : ArmVertex ι n → ℕ}

/-- Every pair admits simultaneous vertex bases and values of the allowed
arrow variables for which the polynomial formula recovers all its arrows. -/
theorem exists_specialization (z : ChainPair h k L) (hz : code z = d) :
    ∃ x : Vars ι n → L, ∀ b, sweepMatrix h k d x b = z.matrixAt b := by
  have f : Feasible h k d := hz ▸ feasible_of_code z
  have a (v : ArmVertex ι n) : ∃ g : GeneralLinearGroup (Fin (armDim v)) L,
      (supportLeft L h k v).map g.val.mulVecLin = z.leftAt v ∧
      (supportRight L h k d v).map g.val.mulVecLin = z.rightAt v := by
    obtain ⟨hl,hr,hi⟩ := support_ranks L h k d f v
    exact align_planes (finrank_of_good hl) (finrank_of_good hr)
      (finrank_of_good (z.good_leftAt v)) (finrank_of_good (z.good_rightAt v))
      (hi.trans (congrFun hz v).symm)
  choose g gl gr using a
  let M := fun b => pullMatrix (g (armSource b)) (g (armTarget b)) (z.matrixAt b)
  have ok (b : ArmArrow ι n) : ∀ i j, M b i j ≠ 0 → Allowed h k d ⟨b,i,j⟩ := by
    apply (allowed_iff_carries b (M b)).mpr
    constructor
    · apply carries_pull
      rw [gl, gl]
      exact z.carries_leftAt b
    · apply carries_pull
      rw [gr, gr]
      exact z.carries_rightAt b
  let x : Vars ι n → L := Sum.elim (fun t => (g t.1).val t.2.1 t.2.2)
    (fun t => M t.1 t.2.1 t.2.2)
  refine ⟨x,fun b => ?_⟩
  have hm : sparseMatrix h k d x b = M b := by
    ext i j
    change (if Allowed h k d ⟨b,i,j⟩ then M b i j else 0) = M b i j
    split
    · rfl
    next hno => exact (by_contra fun hn => hno (ok b i j hn)).symm
  rw [sweepMatrix, hm]
  exact sweep_pull (g (armSource b)) (g (armTarget b)) (z.matrixAt b)

/-- A specialization with invertible vertex matrices has the required
profile. No injectivity of the specialized arrows is needed here. -/
theorem pair_of_specialization (f : Feasible h k d) (x : Vars ι n → L)
    (hu : ∀ v, IsUnit (vertexMatrix x v)) :
    ∃ z : ChainPair h k L, code z = d ∧ ∀ b, z.matrixAt b = sweepMatrix h k d x b := by
  let P := fun v => (supportLeft L h k v).map (vertexMatrix x v).mulVecLin
  let Q := fun v => (supportRight L h k d v).map (vertexMatrix x v).mulVecLin
  let M := sweepMatrix h k d x
  have hd (v) : ∃ D, D * vertexMatrix x v = 1 := ⟨_,(hu v).unit.inv_mul⟩
  have hp (v) : Good (armRank h k v) (P v) := (support_ranks L h k d f v).1.image (hd v)
  have hq (v) : Good (armRank h k v) (Q v) := (support_ranks L h k d f v).2.1.image (hd v)
  have hc (b : ArmArrow ι n) :
      Carries (M b) (P (armSource b)) (P (armTarget b)) ∧
      Carries (M b) (Q (armSource b)) (Q (armTarget b)) := by
    have ok : ∀ i j, sparseMatrix h k d x b i j ≠ 0 → Allowed h k d ⟨b,i,j⟩ := by
      intro i j hij
      by_contra hn
      exact hij (ite_eq_right hn)
    obtain ⟨hl,hr⟩ := (allowed_iff_carries b (sparseMatrix h k d x b)).mp ok
    exact ⟨carries_sweep _ _ hl,carries_sweep _ _ hr⟩
  let z : ChainPair h k L :=
    { ar := fun i => ⟨fun j => M (i, some j), M (i, none)⟩
      H := P none
      P := Q none
      goodH := hp none
      goodP := hq none
      left := fun i =>
        { W := fun j => P (some (i,j))
          good := fun j => hp (some (i,j))
          step := fun j => (hc (i, some j)).1
          terminal := (hc (i, none)).1 }
      right := fun i =>
        { W := fun j => Q (some (i,j))
          good := fun j => hq (some (i,j))
          step := fun j => (hc (i, some j)).2
          terminal := (hc (i, none)).2 } }
  refine ⟨z,?_,?_⟩
  · funext v
    have hp' : z.leftAt v = P v := by rcases v with _ | ⟨i,j⟩ <;> rfl
    have hq' : z.rightAt v = Q v := by rcases v with _ | ⟨i,j⟩ <;> rfl
    have hi : Function.Injective (vertexMatrix x v).mulVecLin :=
      Matrix.mulVec_injective_of_isUnit (hu v)
    rw [code, hp', hq']
    unfold P Q
    rw [← Submodule.map_inf _ hi, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
    exact (support_ranks L h k d f v).2.2
  · rintro ⟨i, _ | j⟩ <;> rfl

end ThreePlane.Profile
