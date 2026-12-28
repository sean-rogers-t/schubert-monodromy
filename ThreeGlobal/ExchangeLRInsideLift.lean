module

public import ThreeGlobal.ExchangeLRInsideFlags

/-!
# Lifting a central subspace through arbitrary repeated arm steps

The pullbacks of the given center form nested upper bounds. Extend the
chosen spaces at each step inside those bounds. This argument only
requires existence, irrespective of the dimension of the lifting fiber.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Inside

open Matrix Module ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR

variable {ι : Type} {n : ℕ} {d : ArmVertex ι n → ℕ} {z : VectorZ ι n}
    {M : Block.Family d ℂ} {H : Slice.Plane (d none)}

def Enough (M : Block.Family d ℂ) (z : VectorZ ι n) (H : Slice.Plane (d none)) : Prop :=
  ∀ i j, z (some (i,j)) ≤ (finrank ℂ (pull M H i j) : ℤ)

abbrev Choice (M : Block.Family d ℂ) (z : VectorZ ι n) (H : Slice.Plane (d none))
    (i : ι) (j : Fin (n+1)) :=
  {U : Submodule ℂ (Fin (Size d i j) → ℂ) // U ≤ pull M H i j ∧
    (finrank ℂ U : ℤ) = z (some (i,j))}

private theorem choose_arm (hz : Valid (asInt d) z) (e : Enough M z H) (i : ι) :
    ∃ u : ∀ j, Choice M z H i j, ∀ j : Fin n,
      ∀ v ∈ (u j.castSucc).val, step M i j *ᵥ v ∈ (u j.succ).val := by
  classical
  have fillAt (j : Fin (n+1)) (A : Submodule ℂ (Fin (Size d i j) → ℂ))
      (ha : A ≤ pull M H i j) (lt : (finrank ℂ A : ℤ) ≤ z (some (i,j))) :
      ∃ U : Choice M z H i j, A ≤ U.val := by
    obtain ⟨C,l,h,eq⟩ := Saturate.intermediate A _ ha (z (some (i,j))).toNat
      (by omega) (Int.toNat_le.mpr (e i j))
    exact ⟨⟨C,h,by rw [eq,Int.toNat_of_nonneg (hz.1 _).1]⟩,l⟩
  obtain ⟨u₀,_⟩ := fillAt 0 ⊥ bot_le (by rw [finrank_bot,Nat.cast_zero]; exact (hz.1 _).1)
  have next (j : Fin n) (U : Choice M z H i j.castSucc) :
      ∃ V : Choice M z H i j.succ, ∀ v ∈ U.val, step M i j *ᵥ v ∈ V.val := by
    let f := (step M i j).mulVecLin
    have le : U.val.map f ≤ pull M H i j.succ :=
      (Submodule.map_mono U.property.1).trans (pull_step i j)
    have h : (finrank ℂ (U.val.map f) : ℤ) ≤ z (some (i,j.succ)) := by
      refine le_trans ?_ (hz.2 (i,some j))
      rw [← show (finrank ℂ U.val : ℤ) = z (armSource (i,some j)) from U.property.2]
      exact Int.ofNat_le.mpr (Submodule.finrank_map_le f U.val)
    obtain ⟨V,hV⟩ := fillAt _ _ le h
    exact ⟨V,fun v hv => hV ⟨_,hv,rfl⟩⟩
  choose extend hextend using next
  refine ⟨Fin.induction (motive := Choice M z H i) u₀ extend,fun j => ?_⟩
  rw [Fin.induction_succ]
  exact hextend j _

theorem has_iff (hz : Valid (asInt d) z) :
    Has M z ↔ ∃ H : Slice.Plane (d none), finrank ℂ H = height z ∧ Enough M z H := by
  constructor
  · rintro ⟨T,k,rfl⟩
    refine ⟨T none,?_,fun i j => Int.ofNat_le.mpr (Submodule.finrank_mono (original_le k i j))⟩
    rw [height,Block.ranks,Int.toNat_natCast]
  rintro ⟨H,sz,e⟩
  choose U hU using choose_arm hz e
  let X : Block.Subspaces d ℂ := fun v => match v with
    | none => H
    | some (i,j) => (U i j).val
  refine ⟨X,?_,?_⟩
  · rintro ⟨i,_|j⟩
    · have h : (U i (Fin.last n)).val ≤ pull M H i (Fin.last n) :=
        (U i (Fin.last n)).property.1
      intro v hv
      have hv' : path M i (Fin.last n) *ᵥ v ∈ H := h hv
      rw [path_last] at hv'
      exact hv'
    exact hU i j
  funext v
  rcases v with _|⟨i,j⟩
  · change (finrank ℂ H : ℤ) = z none
    rw [sz,height,Int.toNat_of_nonneg (hz.1 _).1]
  exact (U i j).property.2

theorem pull_dim (inc : Increasing (asInt d)) (free : AlgebraicIndependent ℚ (Block.values M))
    {F : ι → Diag.Mat (d none) (d none)}
    (flags : ∀ i j, Slice.prefix (F i) (Size d i j) = (path M i j).mulVecLin.range)
    (H : Slice.Plane (d none)) (i : ι) (j : Fin (n+1)) :
    finrank ℂ (pull M H i j) = finrank ℂ ↥(H ⊓ Slice.prefix (F i) (Size d i j)) := by
  have h := (Submodule.equivMapOfInjective _ (path_inj inc free i j) (pull M H i j)).finrank_eq
  rw [pull,Submodule.map_comap_eq] at h
  rw [flags,inf_comm]
  exact h

theorem compress_iff (inc : Increasing (asInt d)) (free : AlgebraicIndependent ℚ (Block.values M))
    {F : ι → Diag.Mat (d none) (d none)} (hf : Tangent.Free F)
    (flags : ∀ i j, Slice.prefix (F i) (Size d i j) = (path M i j).mulVecLin.range)
    (hz : Valid (asInt d) z) :
    Has M z ↔ (Slice.planes F (compress (asInt d) z) (width (asInt d) z)).Nonempty := by
  rw [has_iff hz]
  refine exists_congr fun H => and_congr_right fun sz => ?_
  have size : height (asInt d) = d none := Int.toNat_natCast _
  rw [cuts_iff_marks inc hz hf size sz]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [pull_dim inc free flags]
  simp only [asInt,Int.toNat_natCast,Int.toNat_le]
  rfl

end ThreePlane.Exchange.Algorithm.Inside
