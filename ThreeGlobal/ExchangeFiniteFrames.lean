module

public import ThreeGlobal.ExchangePairSystemLinear
import ThreeBridge.Adapt

/-!
# A finite cover by normalized frames

A normalized frame contains the identity among its rows in some order.
For each fixed choice of rows the frame is unique given the plane.
Different choices may overlap. We use only finiteness and an upper bound,
never equality between the numbers of frames and planes.
-/

@[expose] public section
namespace ThreePlane.Compute.Normal

open PairSystem Module Matrix
variable {E : Type} [Field E] {n k : ℕ}
abbrev Mat (E : Type) (n k : ℕ) := Matrix (Fin n) (Fin k) E

def Pivots (A : Mat E n k) (s : Fin k → Fin n) : Prop :=
  ∀ i j, A (s i) j = if i = j then 1 else 0

theorem columns_le (A : Mat E n k) (B : Mat E k k) : cols (A * B) ≤ cols A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨fun i => B i j,?_⟩
  funext r
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem normalized_exists (P : Submodule E (Fin n → E)) (d : finrank E P = k) :
    ∃ A : Mat E n k, cols A = P ∧ ∃ s, Pivots A s := by
  obtain ⟨A,rfl⟩ := matrix_exists P d
  obtain ⟨s,lin,_⟩ := ThreePlane.Bridge.pick_independent (L := E) A.row
    (A.finrank_span_range_row.trans ((cols_dim A).symm.trans d))
  let B := A.submatrix s id
  have inv : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp lin)
  refine ⟨A * B⁻¹,le_antisymm (columns_le _ _) ?_,s,?_⟩
  · have h := columns_le (A * B⁻¹) B
    rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ inv,Matrix.mul_one] at h
  intro i j
  change (B * B⁻¹) i j = _
  rw [Matrix.mul_nonsing_inv _ inv,Matrix.one_apply]

theorem normalized_unique {A B : Mat E n k} {s : Fin k → Fin n}
    (ha : Pivots A s) (hb : Pivots B s) (e : cols A = cols B) : A = B := by
  ext r j
  have hj : B.col j ∈ cols A := e.symm ▸
    (show B.col j ∈ cols B from Submodule.subset_span ⟨j,rfl⟩)
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hj
  have coord (u : Fin n) := congrFun hx u
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply] at coord
  unfold Pivots at ha hb
  have eq (i : Fin k) : x i = if i = j then 1 else 0 := by
    simpa [ha,hb] using coord (s i)
  simpa [eq] using coord r

theorem finite_frames (X : Set (Submodule E (Fin n → E))) (h : X.Finite) :
    {A : Mat E n k | cols A ∈ X ∧ ∃ s, Pivots A s}.Finite := by
  let Y := {A : Mat E n k | cols A ∈ X ∧ ∃ s, Pivots A s}
  let : Finite ↥X := h
  let f : ↥Y → ↥X × (Fin k → Fin n) :=
    fun A => (⟨cols A.val,A.property.1⟩,A.property.2.choose)
  have inj : Function.Injective f := by
    intro A B e
    have hs : A.property.2.choose = B.property.2.choose := congrArg Prod.snd e
    exact Subtype.ext (normalized_unique A.property.2.choose_spec
      (hs.symm ▸ B.property.2.choose_spec)
      (congrArg (fun z => z.1.val) e))
  exact Finite.of_injective f inj

end ThreePlane.Compute.Normal
