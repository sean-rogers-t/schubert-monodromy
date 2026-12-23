module

public import ThreePlane.Generic
public import ThreePlane.SecondOrder
public import ThreePlane.Fixed

/-!
Uniqueness and the second-order obstruction for planes of dimension ≤ 3.
The target is the geometric generic point of a framed divisor, expressed
through the transcendence degree of the input entries. The fiber below
is the set of actual solution planes. Its finiteness does not imply
absence of first-order infinitesimal deformations.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L F ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Field F]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
variable {H E : Submodule L (Fin n → L)}

def solutions (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ) :=
  {H | Solution g a m H}

/-- The part of a Schubert fiber with a prescribed common subspace. -/
def through (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (E : Submodule L (Fin n → L)) :=
  fixedSupport E (fun ij : ι × Fin k => steps g a m ij.1 ij.2) (fun ij => ij.2.val + 1) k

theorem in_through : H ∈ through g a m E ↔ E ≤ H ∧ Solution g a m H := by
  constructor
  · rintro ⟨he, hh, hf⟩
    exact ⟨he, hh, fun i j => hf (i,j)⟩
  rintro ⟨he, hh, hf⟩
  exact ⟨he, hh, fun ij => hf ij.1 ij.2⟩

theorem finite_through (hf : (solutions g a m).Finite) (E : Submodule L (Fin n → L)) :
    (through g a m E).Finite :=
  hf.subset fun _ hh => (in_through.mp hh).2

variable [Fintype ι]

/-- A finite divisorial fiber in rank ≤ 3 has at most one critical plane.
At a critical plane the fixed-input tangent space has dimension one
modulo frame changes, and no nonzero tangent satisfies the second-order
kernel-lifting equations. -/
theorem generic_ramification (p : Shape a n m) (witness : Positive F a n m)
    (d : Divisorial K g) (hf : (solutions g a m).Finite)
    (hk : k ≤ 3) (h : Solution g a m H) (c : Critical H (steps g a m)) :
    (∀ P, Solution g a m P → Critical P (steps g a m) → P = H) ∧
    finrank L (vertical (joint H (steps g a m))) = finrank L (action H).ker + 1 ∧
    ∀ X Z, CriticalAt H (steps g a m) X → ¬∀ i j, SecondLift H (steps g a m i j) X Z := by
  let _ : CharZero L := Algebra.charZero_of_charZero K L
  let _ : Infinite L := Infinite.of_injective (fun n : ℕ => (n : L)) Nat.cast_injective
  obtain ⟨ω, A, rep, hdim, hall⟩ := generic_shared p witness d h c
  obtain ⟨hn, he⟩ := hall H h c
  have heH := in_through.mpr ⟨he, h⟩
  have hb : k ≤ finrank L (shared A) + 1 := by omega
  have hfin := finite_through hf (shared A)
  have mtn := motions p d h
  have hex := expected p d h
  refine ⟨?_, ?_, ?_⟩
  · intro P hp cp
    exact fixed_unique heH hb hfin (in_through.mpr ⟨(hall P hp cp).2, hp⟩)
  · exact le_antisymm (mtn.vertical_bound hex)
      (Submodule.finrank_lt_finrank_of_lt c.strict)
  · intro X Z hx hz
    have hxE := hx.preserve_shared mtn hex hz hn rep
    have hin : H.map X ≤ H := by
      refine fixed_velocity heH hb hfin hxE ?_
      rintro ⟨i,j⟩ _ ⟨v,hv,rfl⟩
      exact hx.vertical i j v hv
    exact hx.2 (action_eq_zero.mpr fun x hv => hin (Submodule.mem_map.mpr ⟨x,hv,rfl⟩))

end ThreePlane.Frame
