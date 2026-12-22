module

public import Schubert.FoldBlock
public import Schubert.IncidenceCoordinates

@[expose] public section

/-! # The obstruction is preserved by generalization -/

noncomputable section
namespace Schubert.Fold
open Matrix Augmented FrameMap

variable {R S α β ι : Type*} [CommRing R] [CommRing S] [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}
    (e : (ι × β) ≃ Out α β ι a) (ρ : R →+* S)

theorem map_cramer {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R) (b : σ → R) :
    ρ ∘ A.cramer b = (A.map ρ).cramer (ρ ∘ b) := by
  rw [cramer_eq_adjugate_mulVec,cramer_eq_adjugate_mulVec]
  have eq : A.adjugate.map ρ = (A.map ρ).adjugate := ρ.map_adjugate A
  rw [← eq]
  exact funext fun i => ρ.map_mulVec _ b i

omit [Fintype α] [Fintype ι] in
theorem map_M (z : SFrame R α β a) : (M e z).map ρ = M e (sourceMap ρ z) := by
  ext p j
  simp only [M,raw,Matrix.map_apply,of_apply]
  cases e j <;> simp [sourceMap] <;> split <;> simp_all

omit [Fintype ι] [DecidableEq β] [DecidableEq ι] in
theorem map_second (C : ∀ i, Matrix α (Fin (Fintype.card β - a i)) R)
    (x : ι × β → R) :
    ρ ∘ second e C x = second e (fun i => (C i).map ρ) (ρ ∘ x) := by
  let t := (pack e).symm x
  have p (i : ι) : ρ ∘ (C i *ᵥ t.2 i) = (C i).map ρ *ᵥ (ρ ∘ t.2 i) :=
    funext fun r => ρ.map_mulVec _ _ _
  funext ⟨i,r⟩
  change ρ ((t.1 *ᵥ (C i *ᵥ t.2 i)) r) = _
  rw [ρ.map_mulVec,p]
  rfl

theorem map_test (z : SFrame R α β a) (b : ι × β → R) :
    ρ ∘ test e z b = test e (sourceMap ρ z) (ρ ∘ b) := by
  unfold test certificate
  rw [map_cramer,map_second,map_cramer,map_M]
  rfl

theorem test_open {K E : Type*} [Field K] [Field E] [Algebra K R]
    (r : R →ₐ[K] K) (φ : R →+* E) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (w : SFrame R α β a) (h : ∃ b, test e (sourceMap r.toRingHom w) b ≠ 0) :
    ∃ b, test e (sourceMap φ w) b ≠ 0 := by
  obtain ⟨b,hb⟩ := h
  let t := algebraMap K R ∘ b
  have bt : r.toRingHom ∘ t = b := funext fun j => r.commutes (b j)
  rw [← bt,← map_test] at hb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  refine ⟨φ ∘ t,?_⟩
  rw [← map_test]
  exact Function.ne_iff.mpr ⟨j,((hu (test e w t j) hj).map φ).ne_zero⟩

end Schubert.Fold
