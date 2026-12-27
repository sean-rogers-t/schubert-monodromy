module

public import ThreeGlobal.RealizePacking

/-!
# The combined flags are generic and recover the required partial flags
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

namespace Spread

variable {N j : ℕ} {w : Aux n N → L} {r : Raw N → L} {y : ShortValues L ι n N j}
  {z : Address ι n N → L}

theorem output_adjoin (K : Type) [Field K] [Algebra K L] (r : Raw N → L) (w : Aux n N → L) :
    Set.range (output r w) ⊆
      Set.range (algebraMap (Algebra.adjoin K (Set.range (Sum.elim r w))) L) := by
  let A := Algebra.adjoin K (Set.range (Sum.elim r w))
  have hr (i) : r i ∈ A := Algebra.subset_adjoin ⟨.inl i,rfl⟩
  have hw (i) : w i ∈ A := Algebra.subset_adjoin ⟨.inr i,rfl⟩
  have h (i a b) : first r w i a b ∈ A := by
    have p : (U w * P r i) a b ∈ A := by
      rw [Matrix.mul_apply]
      exact A.sum_mem (fun k _ => A.mul_mem (hw _) (hr _))
    rw [first]
    split
    · exact p
    rw [Matrix.add_apply]
    apply A.add_mem p
    rw [Matrix.mul_apply]
    exact A.sum_mem (fun k _ => A.mul_mem (hw _) (hw _))
  rintro _ ⟨(⟨i,b,a⟩|⟨i,b,a⟩),rfl⟩
  · exact ⟨⟨_,h i a b⟩,rfl⟩
  have q : tail r w (idx i) a b ∈ A := by
    rw [tail,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    exact A.add_mem (A.sum_mem (fun k _ => A.mul_mem (h _ _ _) (hw _)))
      (A.sum_mem (fun k _ => A.mul_mem (hw _) (hw _)))
  exact ⟨⟨_,q⟩,rfl⟩

theorem free_with_tail [CharZero K] (hi : AlgebraicIndependent K (Sum.elim r (Sum.elim w z))) :
    AlgebraicIndependent K (Sum.elim (output r w) z) := by
  obtain ⟨hx,hz⟩ := AlgebraicIndependent.sumElim_iff.mp (Independent.reverse (sum_assoc_free hi))
  exact Independent.reverse ((output_free hx).sumElim_of_tower (output_adjoin K r w) hz)

theorem output_map (f : E →+* L) (x : Raw N → E) (t : Aux n N → E) :
    output (f ∘ x) (f ∘ t) = f ∘ output x t := by
  have h (i) : first (f ∘ x) (f ∘ t) i = (first x t i).map f := by
    rw [first,first]
    split
    · rw [Matrix.map_mul]; rfl
    rw [Matrix.map_add _ (map_add f),Matrix.map_mul,Matrix.map_mul]
    rfl
  have p (i) : tail (f ∘ x) (f ∘ t) i = (tail x t i).map f := by
    rw [tail,tail,h,Matrix.map_add _ (map_add f),Matrix.map_mul,Matrix.map_mul]
    rfl
  funext u
  rcases u with ⟨i,b,a⟩|⟨i,b,a⟩
  · exact congrArg (fun A => A a b) (h i)
  exact congrArg (fun A => A a b) (p (idx i))

theorem fix_output {τ : L ≃ₐ[K] L} (hr : Fixes τ r) (hw : Fixes τ w) :
    Fixes τ (output r w) := by
  have e := output_map τ.toAlgHom.toRingHom r w
  change output (τ ∘ r) (τ ∘ w) = τ ∘ output r w at e
  rw [show τ ∘ r = r from funext hr,show τ ∘ w = w from funext hw] at e
  exact congrFun e.symm

theorem fix_pack {τ : L ≃ₐ[K] L} (hr : Fixes τ r) (hw : Fixes τ w)
    (hz : Fixes τ z) (hy : Fixes τ y) : Fixes τ (pack r w z y) :=
  (hy.sum (fix_output hr hw)).extension hz

theorem unpack_fix {τ : L ≃ₐ[K] L} (h : Fixes τ (pack r w z y)) :
    Fixes τ y ∧ Fixes τ (output r w) := by
  have fix := h.of_extension address_injective
  exact ⟨fun i => fix (.inl i),fun i => fix (.inr i)⟩

theorem pack_mapped_free [CharZero K] [Algebra E L] [Algebra K E] [IsScalarTower K E L]
    {x : Raw N → E} {t : Aux n N → E} {u : Address ι n N → E}
    (hi : AlgebraicIndependent K (Sum.elim x (Sum.elim t u)))
    (hy : AlgebraicIndependent E y) :
    AlgebraicIndependent K (pack (mapped L x) (mapped L t) (mapped L u) y) := by
  have h := joint_free (free_with_tail hi) hy
  have eq : algebraMap E L ∘ Sum.elim (output x t) u =
      Sum.elim (output (mapped L x) (mapped L t)) (mapped L u) := by
    rw [mapped,mapped,output_map]
    funext i
    cases i <;> rfl
  rw [eq] at h
  exact extend_free (sum_assoc_free h)

end Spread
end ThreePlane.Exchange.Realize
