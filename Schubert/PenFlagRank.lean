module

public import Schubert.PenFlagFamily
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# A principal open of independent extended frames

Take one upper row and as many lower rows as the old frame has columns.
The augmented square minor uses distinct coefficients of the pencil.
-/

noncomputable section
namespace Schubert.PenFlag
open FrameMap Intrinsic Matrix MvPolynomial

variable {α β ι K : Type} [Fintype β] [Field K] {a : ι → ℕ}

private abbrev Ind (d : ℕ) := Option (Option (Fin d))

private def loc (r : α) (j : ι) (s : Option (Fin (Fintype.card β - a j)) ↪ β) :
    Ind (Fintype.card β - a j) × Ind (Fintype.card β - a j) →
      TgtIdx α β a ⊕ TgtIdx α β a
  | (none, none) => .inr (.inr (.inl (j,r)))
  | (none, some none) => .inl (.inr (.inl (j,r)))
  | (none, some (some k)) => .inl (.inr (.inr (.inl ⟨j,r,k⟩)))
  | (some q, none) => .inr (.inl (j,s q))
  | (some q, some none) => .inl (.inl (j,s q))
  | (some q, some (some k)) => .inl (.inr (.inr (.inr ⟨j,s q,k⟩)))

private theorem loc_injective (r : α) (j : ι) (s : Option (Fin (Fintype.card β - a j)) ↪ β) :
    Function.Injective (loc (a:=a) r j s) := by
  rintro ⟨(_|q), (_|_|k)⟩ ⟨(_|u), (_|_|l)⟩ h <;> simp_all [loc]

private def vec {d : ℕ} (x : K × K × (Fin d → K)) : Ind d → K
  | none => x.1
  | some none => x.2.1
  | some (some k) => x.2.2 k

private def proj {d : ℕ} (r : α) (s : Option (Fin d) ↪ β)
    (x : Ambient K α β) : Ind d → K
  | none => x.1 r
  | some q => x.2 (s q)

private theorem minor_mul (r : α) (j : ι) (s : Option (Fin (Fintype.card β - a j)) ↪ β)
    (x v : TgtIdx α β a → K) (u : K × K × (Fin (Fintype.card β - a j) → K)) :
    (Matrix.of fun p q => Sum.elim x v (loc (a:=a) r j s (p,q))) *ᵥ vec u =
      proj r s (extended x v j u) := by
  rcases u with ⟨b,c,w⟩
  funext p
  rw [mulVec,dotProduct,Fintype.sum_option,Fintype.sum_option,extended_apply,frame_coordinates]
  cases p <;> simp [loc,vec,proj,mul_comm]

private theorem one_minor [Fintype α] (hk : 0 < Fintype.card α)
    (j : ι) (hj : 0 < a j) (hc : a j ≤ Fintype.card β) :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ, R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (x v : TgtIdx α β a → K),
        aeval (Sum.elim x v) R ≠ 0 → Function.Injective (extended x v j) := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hk
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin (Fintype.card β - a j))) ≤ Fintype.card β by
      rw [Fintype.card_option,Fintype.card_fin]
      omega)
  let I := Ind (Fintype.card β - a j)
  let f := loc (a:=a) r j s
  let D := (mvPolynomialX I I ℚ).det
  refine ⟨rename f D,fun h => det_mvPolynomialX_ne_zero I ℚ
    (rename_injective f (loc_injective r j s) (h.trans (map_zero _).symm)),?_⟩
  intro K _ _ x v hr
  let M : Matrix I I K := Matrix.of fun p q => Sum.elim x v (f (p,q))
  have hd : M.det ≠ 0 := by
    rw [aeval_rename] at hr
    change aeval (fun p : I × I => M p.1 p.2) (mvPolynomialX I I ℚ).det ≠ 0 at hr
    rwa [AlgHom.map_det,mvPolynomialX_mapMatrix_aeval] at hr
  intro u w e
  have eq : vec u = vec w := by
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    dsimp only [M,f]
    rw [minor_mul r j s x v,minor_mul r j s x v,e]
  exact Prod.ext (congrFun eq none) (Prod.ext (congrFun eq (some none))
    (funext fun k => congrFun eq (some (some k))))

/-- All extended frames are independent on a common principal open. -/
theorem generic_extended [Fintype α] [Fintype ι] (hk : 0 < Fintype.card α)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β) :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ, R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (x v : TgtIdx α β a → K),
        aeval (Sum.elim x v) R ≠ 0 → ∀ j, Function.Injective (extended x v j) := by
  classical
  choose R hr hi using fun j => one_minor (a:=a) hk j (pos j) (cap j)
  refine ⟨∏ j, R j,Finset.prod_ne_zero_iff.mpr (fun j _ => hr j),?_⟩
  intro K _ _ x v h j
  rw [map_prod,Finset.prod_ne_zero_iff] at h
  exact hi j K x v (h j (Finset.mem_univ j))

end Schubert.PenFlag
