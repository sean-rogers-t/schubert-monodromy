module

public import Schubert.Discriminant

@[expose] public section

/-!
# The nonidentity block of the differential

This calculation works over an arbitrary commutative coefficient ring.
The extra equation coordinates have a positive sign because the moving
first column is obtained by adding the other columns times the mark
coefficients. All matrix reindexings are linear equivalences.
-/

noncomputable section
namespace Schubert.Augmented
open Matrix Framed MvPolynomial

variable {R α β ι : Type*} [CommRing R] [Fintype β] [Fintype ι]
  [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}

abbrev Block (R α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  Matrix β α R × (∀ i, Fin (Fintype.card β - a i) → R)

def pack (e : (ι × β) ≃ Out α β ι a) :
    Block R α β a ≃ₗ[R] (ι × β → R) where
  toFun x j := match e j with
    | .inl (t,q) => x.1 q t
    | .inr ⟨i,h⟩ => x.2 i h
  invFun y := (Matrix.of fun q t => y (e.symm (.inl (t,q))),
    fun i h => y (e.symm (.inr ⟨i,h⟩)))
  left_inv x := by
    apply Prod.ext
    · ext q t
      simp
    · funext i h
      simp
  right_inv y := by
    funext j
    obtain ⟨l,rfl⟩ := e.symm.surjective j
    rcases l with ⟨t,q⟩|⟨i,h⟩ <;> simp
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    cases e j <;> rfl
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply]
    cases e j <;> rfl

def raw (e : (ι × β) ≃ Out α β ι a) (v : ι → α → R)
    (B : ∀ i, Matrix β (Fin (Fintype.card β - a i)) R) :
    Matrix (ι × β) (ι × β) R :=
  Matrix.of fun p j => match e j with
    | .inl (t,q) => if p.2 = q then v p.1 t else 0
    | .inr ⟨i,h⟩ => if p.1 = i then B i p.2 h else 0

omit [Fintype ι] in
theorem raw_field {K : Type*} [Field K] (e : (ι × β) ≃ Out α β ι a)
    (v : ι → α → K) (N : Equations K ι β a) :
    raw e v (fun i => Matrix.of fun r h => N i (Pi.single r 1) h) = matrix e v N := by
  ext p j
  simp only [raw,matrix,of_apply]
  cases e j <;> rfl

theorem raw_apply [Fintype α] (e : (ι × β) ≃ Out α β ι a) (v : ι → α → R)
    (B : ∀ i, Matrix β (Fin (Fintype.card β - a i)) R) (z : Block R α β a)
    (i : ι) (r : β) :
    (raw e v B *ᵥ pack e z) (i,r) = (z.1 *ᵥ v i + B i *ᵥ z.2 i) r := by
  change ∑ j, raw e v B (i,r) j * pack e z j = _
  rw [← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma]
  simp [raw,pack,ite_mul, mulVec, dotProduct, mul_comm]

omit [Fintype ι] in
theorem raw_universal (k δ : Type*) [Field k] (e : (ι × β) ≃ Out α β ι a) :
    raw e (fun i t => X (.inl (.inl (t,i))))
      (fun i => Matrix.of fun r h => X (.inl (.inr (⟨i,h⟩,r)))) =
      universalMatrix k δ e := by
  ext p j
  simp only [raw,universalMatrix,of_apply]
  cases e j <;> rfl

end Schubert.Augmented
