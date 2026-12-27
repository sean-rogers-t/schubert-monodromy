module

public import ThreeGlobal.ExchangeCovExponent

/-!
# Assembly of the character over the constant field

A vertex of dimension zero contributes exponent zero. We never use
multiplicativity at a singular matrix.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.FrameLaw

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block CutField

variable {K L E R S ι J T : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    [CommRing R] [CommRing S] {n : ℕ} {h z : ArmVertex ι n → ℕ}

def factor [Fintype ι] (σ : VectorZ ι n) (U : VertexMaps h h K) : K :=
  ∏ v, (U v).det ^ σ v

variable {e : J ≃ Block.Index h ⊕ T} {p : MvPolynomial J K}
  {χ : VertexMaps h h K → K}

section
variable [DecidableEq (ArmVertex ι n)]

theorem vertex_character
    (nz : ∀ A, Good A → χ A ≠ 0)
    (mul : ∀ A B, Good A → Good B → χ (A*B) = χ A * χ B)
    (v : ArmVertex ι n) :
    MatChar (χ ∘ unitAt h v) where
  nz _ h := nz _ (good_at _ h)
  mul A B a b := by
    have eq : unitAt h v (A*B) = unitAt h v A * unitAt h v B := by
      unfold unitAt
      rw [Pi.mulSingle_mul]
    simp only [Function.comp_apply,eq,mul _ _ (good_at _ a) (good_at _ b)]

theorem vertex_power [CharZero K]
    (np : p ≠ 0) (hp : ∀ A, Good A → change e A p = C (χ A) * p)
    (v : ArmVertex ι n) (k : MatChar (χ ∘ unitAt h v)) :
    ∃ m : ℤ, ∀ A, A.det ≠ 0 → χ (unitAt h v A) = A.det ^ m := by
  suffices aux : ∃ m : ℤ, ∀ i t, t ≠ 0 →
      (χ ∘ unitAt h v) (MatChar.scale i t) = t ^ m by
    obtain ⟨m,hm⟩ := aux
    exact ⟨m,k.value m hm⟩
  cases isEmpty_or_nonempty (Fin (h v)) with
  | inl empty => exact ⟨0,fun i => isEmptyElim i⟩
  | inr a =>
    obtain ⟨i⟩ := a
    obtain ⟨m,hm⟩ := char_scale e np hp v i
    exact ⟨m,fun j t ht => (k.exchange j i ht).trans (hm t ht)⟩

theorem combine [Fintype ι]
    (nz : ∀ A, Good A → χ A ≠ 0)
    (mul : ∀ A B, Good A → Good B → χ (A*B) = χ A * χ B)
    (σ : VectorZ ι n)
    (val : ∀ v A, A.det ≠ 0 → χ (unitAt h v A) = A.det ^ σ v)
    {U : VertexMaps h h K} (hu : Good U) :
    χ U = factor σ U := by
  let part (s : Finset (ArmVertex ι n)) : VertexMaps h h K := fun v => if v ∈ s then U v else 1
  have good (s : Finset (ArmVertex ι n)) : Good (part s) := by
    intro v
    unfold part
    split_ifs
    · exact hu _
    simp
  have one : Good (1 : VertexMaps h h K) := fun _ => by simp
  have done (s : Finset (ArmVertex ι n)) :
      χ (part s) = ∏ v ∈ s, (U v).det ^ σ v := by
    induction s using Finset.induction_on with
    | empty =>
      have e := mul _ _ one one
      rw [one_mul] at e
      rw [show part ∅ = 1 by funext v; simp [part],Finset.prod_empty]
      exact mul_left_cancel₀ (nz _ one) (e.symm.trans (mul_one _).symm)
    | @insert v s hv ih =>
      have eq : part (insert v s) = unitAt h v (U v) * part s := by
        funext u
        by_cases hyp : u = v
        · subst u
          simp [part,unitAt,hv]
        simp [part,unitAt,hyp]
      rw [eq,mul _ _ (good_at _ (hu v)) (good _),ih,val _ _ (hu v),Finset.prod_insert hv]
  have eq : part Finset.univ = U := by funext v; simp [part]
  exact eq ▸ done Finset.univ
end

theorem Stable.over_constants [Fintype ι] [CharZero K] [Infinite K] (s : Stable e p) :
    ∃ σ : VectorZ ι n, ∀ U : VertexMaps h h K, Good U →
      change e U p = C (factor σ U) * p := by
  classical
  obtain ⟨χ,nz,mul,law⟩ := s.character
  choose σ val using fun v => vertex_power s.ne law v (vertex_character nz mul v)
  exact ⟨σ,fun U hu => by rw [law _ hu,combine nz mul σ val hu]⟩

end ThreePlane.Exchange.Branch.FrameLaw
