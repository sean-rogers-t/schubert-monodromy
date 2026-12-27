module

public import ThreeGlobal.ExchangeGenericFixed
import ThreeGlobal.BranchLabelRationalFree

/-!
# Constants in the splitting field of a generic Schubert problem

Both actions give the same fixed field of the pointwise kernel.
Its elements algebraic over the ground field are exactly the ground
field elements. The coefficients are arbitrary of characteristic zero.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover
open ThreePlane.Exchange ThreePlane.Exchange.Branch

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

private theorem same_kernel {G Ω Ψ : Type} [Group G] {π : G →* Equiv.Perm Ω}
    {ρ : G →* Equiv.Perm Ψ} (e : Ω ≃ Ψ) (he : ∀ g x, e (π g x) = ρ g (e x)) :
    π.ker = ρ.ker := by
  apply SetLike.ext
  intro g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    apply Equiv.Perm.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (he g x).symm.trans (by rw [h]; rfl)
  intro h
  apply Equiv.Perm.ext
  intro x
  apply e.injective
  exact (he g x).trans (by rw [h]; rfl)

include s in
omit [CharZero K] in
theorem arithmetic_kernel :
    (geometricAction K n m a).ker = (incidenceAction K n m a).ker :=
  (same_kernel (fieldLifts (generic_rows K n m a) s.size)
    (incidence_equivariant K a s.size)).symm

omit [Fintype ι] in
private theorem constants {z : Generic K ι n}
    (hz : ∀ σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n, σ z = z)
    (ha : IsAlgebraic K z) :
    z ∈ Set.range (algebraMap K (Generic K ι n)) := by
  let R := CellRing K ι n
  let F := CellField K ι n
  let E := Generic K ι n
  obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k := F) z).mpr hz)
  obtain ⟨y,hi,_,hy⟩ := generic_entries K ι n
  apply Residual.rational_of_free hi _ ha
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R x
  rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply] at hx
  have haeval (p : R) : algebraMap R E p ∈ Algebra.adjoin K (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact (AlgHom.mem_range _).mpr ⟨p,DFunLike.congr_fun hy p⟩
  exact IntermediateField.mem_adjoin_iff_div.mpr ⟨_,haeval p,_,haeval q,hx.symm⟩

include s in
/-- No new algebraic constants in the common splitting field of the
solution and incidence permutations. -/
theorem arithmetic_regular (z : Generic K ι n) :
    (z ∈ IntermediateField.fixedField (geometricAction K n m a).ker ∧ IsAlgebraic K z) ↔
      z ∈ Set.range (algebraMap K (Generic K ι n)) := by
  constructor
  · rintro ⟨h,ha⟩
    refine constants (fun σ => ?_) ha
    obtain ⟨τ,fixed,eq,_⟩ := arithmetic_fixed_constants s σ
    have hm : τ⁻¹ * σ ∈ (geometricAction K n m a).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel]
    have he := (IntermediateField.mem_fixedField_iff _ _).mp h _ hm
    change τ.symm (σ z) = z at he
    exact (τ.symm_apply_eq.mp he).trans (fixed z ha)
  rintro ⟨c,rfl⟩
  refine ⟨(IntermediateField.mem_fixedField_iff _ _).mpr (fun σ _ => ?_),?_⟩
  · rw [IsScalarTower.algebraMap_apply K (CellField K ι n),σ.commutes]
  exact isAlgebraic_algebraMap c

end ThreePlane.Place
