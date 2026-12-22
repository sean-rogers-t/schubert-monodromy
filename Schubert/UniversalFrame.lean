module

public import Schubert.Differential

@[expose] public section

/-!
# Coordinates of the moving-frame map over a commutative ring

The marked coordinates put the mark and equation variables first, in the
order used by the augmented determinant. The remaining variables are the
graph, the marked-line coefficients and the upper frame blocks. Both the
forgetful map and its differential commute with substitution into another
ring. Differentiating the coordinate functions gives the same differential.
-/

namespace Schubert.FrameMap
open Matrix

/-- Source coordinates in the order of the marked chart. -/
abbrev SrcIdx (α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  Framed.Labels α β ι ((β × α) ⊕ (Σ i, Fin (Fintype.card β - a i)) ⊕
    (Σ i, α × Fin (Fintype.card β - a i))) a

/-- Target coordinates in the order of the four input-frame blocks. -/
abbrev TgtIdx (α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  (ι × β) ⊕ (ι × α) ⊕ (Σ i, α × Fin (Fintype.card β - a i)) ⊕
    (Σ i, β × Fin (Fintype.card β - a i))

variable {R α β ι : Type*} [CommRing R] [Fintype β] {a : ι → ℕ}

/-- Read the marked parameters as a single family of scalar coordinates. -/
def sEquiv : Source R α β (fun i ↦ Fintype.card β - a i) ≃ₗ[R] (SrcIdx α β a → R) where
  toFun z
    | .inl (.inl (r, i)) => z.2.1 i r
    | .inl (.inr (⟨i, j⟩, r)) => z.2.2.2 i r j
    | .inr l => match l with
      | .inl (r, t) => z.1.1 r t
      | .inr (.inl ⟨i, j⟩) => z.1.2 i j
      | .inr (.inr ⟨i, t, j⟩) => z.2.2.1 i t j
  invFun x :=
    ((Matrix.of (fun r t ↦ x (.inr (.inl (r, t)))), fun i j ↦ x (.inr (.inr (.inl ⟨i, j⟩)))),
      (fun i r ↦ x (.inl (.inl (r, i)))),
      (fun i ↦ Matrix.of fun t j ↦ x (.inr (.inr (.inr ⟨i, t, j⟩)))),
      fun i ↦ Matrix.of fun r j ↦ x (.inl (.inr (⟨i, j⟩, r))))
  left_inv _ := rfl
  right_inv x := by
    funext j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  map_add' x y := by
    funext j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  map_smul' c x := by
    funext j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

/-- Read the input frames as a single family of scalar coordinates. -/
def tEquiv : Target R α β (fun i ↦ Fintype.card β - a i) ≃ₗ[R] (TgtIdx α β a → R) where
  toFun y
    | .inl (i, r) => y.1 i r
    | .inr (.inl (i, t)) => y.2.1 i t
    | .inr (.inr (.inl ⟨i, t, j⟩)) => y.2.2.1 i t j
    | .inr (.inr (.inr ⟨i, r, j⟩)) => y.2.2.2 i r j
  invFun x :=
    ((fun i r ↦ x (.inl (i, r))), (fun i t ↦ x (.inr (.inl (i, t)))),
      (fun i ↦ Matrix.of fun t j ↦ x (.inr (.inr (.inl ⟨i, t, j⟩)))),
      fun i ↦ Matrix.of fun r j ↦ x (.inr (.inr (.inr ⟨i, r, j⟩))))
  left_inv _ := rfl
  right_inv x := by
    funext j
    rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl
  map_add' x y := by
    funext j
    rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl
  map_smul' c y := by
    funext j
    rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

variable [Fintype α] {S : Type*} [CommRing S]

/-- Substituting into the coordinates commutes with forgetting the marks. -/
theorem map_polynomial (f : R →+* S) (x : SrcIdx α β a → R) :
    (fun j ↦ f (tEquiv (a := a) (forget ((sEquiv (a := a)).symm x)) j)) =
      tEquiv (a := a) (forget ((sEquiv (a := a)).symm (fun i ↦ f (x i)))) := by
  let z := (sEquiv (a := a)).symm x
  let y := (sEquiv (a := a)).symm (fun i ↦ f (x i))
  funext j
  rcases j with ⟨i,r⟩ | ⟨i,t⟩ | ⟨i,t,l⟩ | ⟨i,r,l⟩
  · change f ((forget z).1 i r) = (forget y).1 i r
    simp only [forget, w0, Pi.add_apply, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul]
    rfl
  · change f (w0 z i t) = w0 y i t
    simp only [w0, Pi.add_apply, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul]
    rfl
  · rfl
  · change f ((forget z).2.2.2 i r l) = (forget y).2.2.2 i r l
    simp only [forget, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul]
    rfl

/-- The same substitution commutes with the linear term, including the
coordinates of the velocity. -/
theorem map_polynomial_diff (f : R →+* S) (x dx : SrcIdx α β a → R) :
    (fun j ↦ f (tEquiv (a := a) (differential ((sEquiv (a := a)).symm x)
      ((sEquiv (a := a)).symm dx)) j)) =
    tEquiv (a := a) (differential ((sEquiv (a := a)).symm (fun i ↦ f (x i)))
      ((sEquiv (a := a)).symm (fun i ↦ f (dx i)))) := by
  let z := (sEquiv (a := a)).symm x
  let dz := (sEquiv (a := a)).symm dx
  let y := (sEquiv (a := a)).symm (fun i ↦ f (x i))
  let dy := (sEquiv (a := a)).symm (fun i ↦ f (dx i))
  funext j
  rcases j with ⟨i,r⟩ | ⟨i,t⟩ | ⟨i,t,l⟩ | ⟨i,r,l⟩
  · change f ((lin z dz).1 i r) = (lin y dy).1 i r
    simp only [lin, w0, dw0, Pi.add_apply, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul]
    rfl
  · change f (dw0 z dz i t) = dw0 y dy i t
    simp only [dw0, Pi.add_apply, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul]
    rfl
  · rfl
  · change f ((lin z dz).2.2.2 i r l) = (lin y dy).2.2.2 i r l
    simp only [lin, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul]
    rfl

variable {k : Type*} [Field k] [Algebra k R]

private theorem deriv_dot_rule {J : Type*} [Fintype J] (D : Derivation k R R)
    (x y dx dy : J → R) (hx : ∀ j, D (x j) = dx j) (hy : ∀ j, D (y j) = dy j) :
    D (x ⬝ᵥ y) = dx ⬝ᵥ y + x ⬝ᵥ dy := by
  simp only [dotProduct, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.leibniz, hx, hy, smul_eq_mul, smul_eq_mul, mul_comm (y j), add_comm]

/-- The chain rule in scalar coordinates over an arbitrary algebra of the
ground field, including the polynomial ring of the chart. -/
theorem derivative_polynomial (D : Derivation k R R) (x : SrcIdx α β a → R) :
    (fun j ↦ D (tEquiv (a := a) (forget ((sEquiv (a := a)).symm x)) j)) =
      tEquiv (a := a) (differential ((sEquiv (a := a)).symm x)
        ((sEquiv (a := a)).symm (fun i ↦ D (x i)))) := by
  let z := (sEquiv (a := a)).symm x
  let dz := (sEquiv (a := a)).symm (fun i ↦ D (x i))
  have upper (i : ι) (t : α) : D (w0 z i t) = dw0 z dz i t := by
    change D (z.2.1 i t + z.2.2.1 i t ⬝ᵥ z.1.2 i) = _
    rw [map_add, deriv_dot_rule D (z.2.2.1 i t) (z.1.2 i) (dz.2.2.1 i t) (dz.1.2 i)
      (fun _ ↦ rfl) (fun _ ↦ rfl), ← add_assoc]
    rfl
  funext j
  rcases j with ⟨i,r⟩ | ⟨i,t⟩ | ⟨i,t,l⟩ | ⟨i,r,l⟩
  · change D (z.1.1 r ⬝ᵥ w0 z i + z.2.2.2 i r ⬝ᵥ z.1.2 i) = _
    rw [map_add, deriv_dot_rule D (z.1.1 r) (w0 z i) (dz.1.1 r) (dw0 z dz i)
      (fun _ ↦ rfl) (upper i),
      deriv_dot_rule D (z.2.2.2 i r) (z.1.2 i) (dz.2.2.2 i r) (dz.1.2 i)
        (fun _ ↦ rfl) (fun _ ↦ rfl), ← add_assoc]
    rfl
  · exact upper i t
  · rfl
  · change D (z.1.1 r ⬝ᵥ (fun t ↦ z.2.2.1 i t l) + z.2.2.2 i r l) = _
    rw [map_add, deriv_dot_rule D (z.1.1 r) (fun t ↦ z.2.2.1 i t l)
      (dz.1.1 r) (fun t ↦ dz.2.2.1 i t l) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rfl

end Schubert.FrameMap
