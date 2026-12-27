module

public import ThreeGlobal.ExchangeObserveDepends
public import ThreeGlobal.ExchangeReservoirMark
import Mathlib.Algebra.CharZero.Infinite

/-!
# The kernel and image rank tests from the mixed equation
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ} [Fintype ι]

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

open ThreePlane.Cover Branch

variable {b : ArmVertex ι n → ℕ} {D : Family b L} {r : VectorZ ι n}
  {P : MvPolynomial (Block.Index a ⊕ Block.Index b) K}

omit [Fintype ι] in
theorem mixed_tests (d : RankDivisor K M D r)
    (gen : entryIdeal K (Sum.elim (values M) (values D)) = Ideal.span {P}) :
    Prime P ∧ MixedAt (Equiv.refl _) P M (values D) ∧
      MixedAt (Equiv.sumComm _ _) P D (values M) := by
  have nz : P ≠ 0 := fun h => Ideal.ne_bot_of_height_eq_one d.height
    (gen.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hp : Prime P := (Ideal.span_singleton_prime nz).mp (by rw [← gen]; exact RingHom.ker_isPrime _)
  obtain ⟨left,right⟩ := mixed_variables d.left d.right nz
    (by rw [gen]; exact Ideal.subset_span (by simp))
  refine ⟨hp,⟨gen,left,right⟩,⟨?_,right,left⟩⟩
  have order : Sum.elim (values D) (values M) ∘ Equiv.sumComm _ _ =
      Sum.elim (values M) (values D) := by
    funext i
    cases i <;> rfl
  rw [order, gen]

variable [CharZero K] [IsAlgClosed L]

/-- The test on the restriction uses perturbations landing in the
fixed mark, since the mark lies in all kernels of this size. -/
theorem kernel_test (d : RankDivisor K M D r)
    (gen : entryIdeal K (Sum.elim (values M) (values D)) = Ideal.span {P})
    (hyp : P ∈ incidenceIdeal K a b r) (h : Covariant L (Equiv.refl _) P σ) :
    ∃ t : RankTest M, t.kernel = asInt a - r ∧ ∀ s, characterWeight σ s = 0 →
      Depends (Equiv.refl _) true P s → t.Descends s := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨hp,m,_⟩ := mixed_tests d gen
  refine ⟨⟨characterWeight σ,h.semi m.nonzero,m.gradient h,m.observation h,asInt a-r,?_⟩,
    rfl,fun _ z dep => ⟨z,m.on_first h dep⟩⟩
  intro I k fixed bound
  obtain ⟨Q,_,comm,rk,_⟩ := d.line
  have dep : Depends (Equiv.refl _) false P (ranks I) :=
    fixed.depends d.left k (fun _ w => m.kernel_minors hyp d.left comm rk bound w)
  exact ⟨h.weight_zero_of_depends hp m.last d.left k (fixed.free d.left) dep,
    m.on_last h dep⟩

/-- On the quotient the mark contains all images of this size, so
the permitted changes kill the mark at the sources of the arrows. -/
theorem image_test (d : RankDivisor K M D r)
    (gen : entryIdeal K (Sum.elim (values M) (values D)) = Ideal.span {P})
    (hyp : P ∈ incidenceIdeal K a b r) (h : Covariant L (Equiv.sumComm _ _) P σ) :
    ∃ t : ImageTest D, t.image = r ∧ ∀ s, characterWeight σ s = 0 →
      Depends (Equiv.sumComm _ _) false P s → t.Descends s := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨hp,_,m⟩ := mixed_tests d gen
  refine ⟨⟨characterWeight σ,h.semi m.nonzero,m.gradient h,m.observation h,r,?_⟩,
    rfl,fun _ z dep => ⟨z,m.on_last h dep⟩⟩
  intro I k fixed bound
  obtain ⟨Q,_,comm,rk,_⟩ := d.line
  have dep : Depends (Equiv.sumComm _ _) true P (ranks I) :=
    fixed.depends d.right k (fun _ w => m.image_minors hyp d.right comm rk bound w)
  exact ⟨h.weight_zero_of_depends hp m.last d.right k (fixed.free d.right) dep,
    m.on_first h dep⟩

end ThreePlane.Exchange.Obstruction
