module

public import ThreeGlobal.BranchCoreDistance

/-!
# The restrictions of two normalized motions agree on a constant-rank branch
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}


open Branch
variable [IsDomain R] {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} [IsLocalHom ρ]
    {U U' : g.Graphs R} {V V' : h.Graphs R}

theorem flat_comparison (hj : Function.Injective j) {u : R} (hu : u ≠ 0)
    (redU : ∀ w, (U' w).map ρ = (U w).map ρ) (redV : ∀ w, (V' w).map ρ = (V w).map ρ)
    (flat : rk (g.evalAt U j ⊔ h.evalAt V j) = rk (g.evalAt U ρ ⊔ h.evalAt V ρ))
    (eq : rk (g.evalAt U' j ⊔ h.evalAt V' j) = rk (g.evalAt U j ⊔ h.evalAt V j))
    (v) (D F : Matrix (Fin (armDim v)) (Fin (armDim v)) R)
    (d : g.splitProj U' v - g.splitProj U v = u • D)
    (f : h.splitProj V' v - h.splitProj V v = u • F) :
    D.map ρ - F.map ρ ∈ stable ((g.evalAt U ρ ⊓ h.evalAt V ρ) v)
      ((g.evalAt U ρ ⊔ h.evalAt V ρ) v) := by
  let Z := (1 - h.splitProj V' v)*D - F*g.splitProj U v
  have diff : between U' V' v - between U V v = u • Z := by
    unfold between Z
    rw [smul_sub,← Matrix.mul_smul,← Matrix.smul_mul,← d,← f,Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.sub_mul,Matrix.one_mul]
    abel
  have red : (between U' V' v).map ρ = (between U V v).map ρ := by
    rw [between_map,between_map,funext redU,funext redV]
  have flat' : rk (g.evalAt U' j ⊔ h.evalAt V' j) = rk (g.evalAt U' ρ ⊔ h.evalAt V' ρ) := by
    rw [eq,flat]
    unfold evalAt
    rw [funext redU,funext redV]
  intro x hx
  let X := fun w => (U w).map ρ
  let Y := fun w => (V w).map ρ
  have p := proj_fix X v x hx.1
  have h0 : (between U V v).map ρ *ᵥ x = 0 := by
    rw [between_map,between,← mulVec_mulVec,p,sub_mulVec,one_mulVec,
      proj_fix Y _ _ hx.2,sub_self]
  have a := flat_difference hj hu diff red (flat_at U V j ρ v flat)
    (flat_at U' V' j ρ v flat') x h0
  obtain ⟨z,hz⟩ := a
  unfold Z at hz
  rw [mulVecLin_apply,between_map,between,← mulVec_mulVec,sub_mulVec,one_mulVec,
    Matrix.map_sub _ (map_sub ρ),Matrix.map_mul,Matrix.map_mul,
    Matrix.map_sub _ (map_sub ρ),Matrix.map_one _ (map_zero _) (map_one _),
    proj_map,proj_map,funext redV,sub_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,
    ← mulVec_mulVec,p] at hz
  refine Submodule.mem_sup.mpr ⟨_,proj_mem X _ z,_,
    (h.packet Y v).sub_mem (proj_mem Y _ (D.map ρ *ᵥ x)) (proj_mem Y _ (g.splitProj X v *ᵥ z)),?_⟩
  rw [sub_mulVec,← add_sub_assoc,← sub_add_eq_add_sub,hz]
  abel

end PacketChart

end ThreePlane.Exchange
