module

public import Schubert.Intrinsic
public import Schubert.FrameDerivative
public import Schubert.CommonTangent
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Generic velocities lift through every plane

For any subspace H, choose a projection P onto H. The commutator
[D,P] is linear even though coordinatewise field differentiation D
is only linear over the ground field. On H it gives D modulo H.
This avoids choosing any graph or marked-column pivots for H.
-/

noncomputable section
namespace Schubert.Intrinsic
open Matrix FrameInputs FrameMap

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K] {d : ι → ℕ}

def derive (D : Derivation k K K) (v : Ambient K α β) : Ambient K α β :=
  (D ∘ v.1, D ∘ v.2)

theorem derive_add (D : Derivation k K K) (v w : Ambient K α β) :
    derive D (v+w) = derive D v + derive D w := by
  ext <;> simp [derive]

theorem derive_smul (D : Derivation k K K) (a : K) (v : Ambient K α β) :
    derive D (a • v) = a • derive D v + D a • v := by
  ext <;> simp [derive, D.leibniz, mul_comm]

def commutator (D : Derivation k K K) (P : Ambient K α β →ₗ[K] Ambient K α β) :
    Ambient K α β →ₗ[K] Ambient K α β where
  toFun v := derive D (P v) - P (derive D v)
  map_add' v w := by rw [map_add, derive_add, derive_add, map_add, add_sub_add_comm]
  map_smul' a v := by
    rw [map_smul, derive_smul, derive_smul, map_add, map_smul, map_smul,
      add_sub_add_right_eq_sub, RingHom.id_apply, smul_sub]

theorem derive_mod (D : Derivation k K K) (H : Submodule K (Ambient K α β)) :
    ∃ T : Ambient K α β →ₗ[K] Ambient K α β, ∀ v ∈ H, derive D v - T v ∈ H := by
  obtain ⟨p,hp⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  let P := H.subtype.comp p
  refine ⟨commutator D P,fun v hv => ?_⟩
  have fix : P v = v := congrArg Subtype.val (DFunLike.congr_fun hp (⟨v,hv⟩ : H))
  change derive D v - (derive D (P v) - P (derive D v)) ∈ H
  rw [fix,sub_sub_cancel]
  exact (p (derive D v)).property

private theorem product_rule {J : Type*} [Fintype J] (D : Derivation k K K)
    (a : K) (x : K) (r t : J → K) :
    D (a * x + r ⬝ᵥ t) = a * D x + (D ∘ r) ⬝ᵥ t + (D a * x + r ⬝ᵥ (D ∘ t)) := by
  rw [map_add,D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm x,add_add_add_comm (a * _)]
  congr 1
  rw [dotProduct,map_sum,dotProduct,dotProduct,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Function.comp_apply, D.leibniz, smul_eq_mul, mul_comm,add_comm]

theorem derive_frame (D : Derivation k K K) (y : Target K α β d)
    (i : ι) (a : K) (t : Fin (d i) → K) :
    derive D (frame y i (a,t)) =
    frame (differentiateTarget D y) i (a,t) + frame y i (D a,D ∘ t) := by
  refine Prod.ext ?_ ?_
  · funext r
    exact product_rule D a (y.2.1 i r) (y.2.2.1 i r) t
  · funext r
    exact product_rule D a (y.1 i r) (y.2.2.2 i r) t

theorem derive_allowed (D : Derivation k K K) (y : Target K α β d)
    (H : Submodule K (Ambient K α β)) : differentiateTarget D y ∈ allowed H y := by
  obtain ⟨T,hT⟩ := derive_mod D H
  refine ⟨T,?_⟩
  rintro i ⟨a,t⟩ hx
  have h := hT _ hx
  rw [derive_frame] at h
  refine Submodule.mem_sup.mpr ⟨_,h,_,⟨-(D a,D ∘ t),rfl⟩,?_⟩
  rw [map_neg]
  abel

variable {E : Type*} [Field E] [Algebra K E] [CharZero K] [Fintype α] [Fintype β] [Fintype ι]
  {a : ι → ℕ}
open Derivative Augmented

/-- All competing planes with a proper space of compatible velocities
give the same necessary hyperplane, even outside the source graph chart. -/
theorem compare (e : (ι × β) ≃ Out α β ι a)
    (z : SFrame K α β a) (prime : GenericDivisor k (entries z))
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (targetEntries (forget z))) K)
    (H : Submodule E (Ambient E α β))
    (proper : allowed H (mapTarget E (forget z)) ≠ ⊤) :
    allowed H (mapTarget E (forget z)) ≤ LinearMap.range (differential (mapSource E z)) := by
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨L,inj,along⟩ := transverse z prime alg
  have dim := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  apply Branch.hyperplane (differential z) L dim inj (targetLinear E)
    (target_span (K := K) E α β _) _ _ proper
  intro x hx
  constructor
  · obtain ⟨D,rfl⟩ := along x hx
    obtain ⟨D',ext⟩ := Derivative.extend (E := E) D
    rw [differentiate_forget,targetLinear_apply, ← map_derive D D' ext]
    exact derive_allowed D' _ _
  · exact ⟨mapSource E x,map_differential E z x⟩

end Schubert.Intrinsic
