module

public import ThreeGlobal.RankObstructionSplit

/-!
# Specializing a splitting while keeping its vertex ranks

Specialize the entries of a splitting simultaneously to the constant
field. The four inverse equations and the lower block equation are
polynomial, so the new splitting has the same dimensions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

private def vertexSet (X : VertexMaps a b L) : Set L :=
  Set.range fun t : Σ v, Fin (b v) × Fin (a v) => X t.1 t.2.1 t.2.2

omit [Field L] in
private theorem finite_vertexSet [Fintype ι] (X : VertexMaps a b L) :
    (vertexSet X).Finite := by
  classical
  exact Set.finite_range _

namespace Reduction

variable {m r t : ℕ} {R : Subalgebra K L}

private def definedIn (R : Subalgebra K L) (A : Matrix (Fin r) (Fin t) L) : Prop :=
  ∀ i j, A i j ∈ R

private theorem mul_closed {A : Matrix (Fin m) (Fin r) L}
    {B : Matrix (Fin r) (Fin t) L} (h : definedIn R A) (k : definedIn R B) :
    definedIn R (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact R.sum_mem fun u _ => R.mul_mem (h i u) (k u j)

variable (φ : R →ₐ[K] L)

private def val (x : L) : L := by
  classical
  exact if h : x ∈ R then φ ⟨x,h⟩ else 0

private theorem eval {x : L} (h : x ∈ R) : val φ x = φ ⟨x,h⟩ := by simp [val,h]

private theorem fixed {x : L} (h : x ∈ Set.range (algebraMap K L)) : val φ x = x := by
  obtain ⟨z,rfl⟩ := h
  rw [eval φ (R.algebraMap_mem z)]
  exact φ.commutes z

private theorem zero : val φ 0 = 0 := fixed φ ⟨0,map_zero _⟩
private theorem one : val φ 1 = 1 := fixed φ ⟨1,map_one _⟩

private theorem mul {A : Matrix (Fin m) (Fin r) L} {B : Matrix (Fin r) (Fin t) L}
    (h : definedIn R A) (k : definedIn R B) :
    (A * B).map (val φ) = A.map (val φ) * B.map (val φ) := by
  let Y : Matrix (Fin m) (Fin r) R := Matrix.of fun i j => ⟨_,h i j⟩
  let Z : Matrix (Fin r) (Fin t) R := Matrix.of fun i j => ⟨_,k i j⟩
  have eq : A * B = (Y * Z).map R.val := by rw [Matrix.map_mul]; rfl
  have e (x : R) : val φ x.val = φ x := eval _ x.prop
  have y : A.map (val φ) = Y.map φ := by ext i j; exact e (Y i j)
  have z : B.map (val φ) = Z.map φ := by ext i j; exact e (Z i j)
  rw [eq,y,z,← Matrix.map_mul]
  ext i j
  exact e _

private theorem add {A B : Matrix (Fin m) (Fin t) L} (h : definedIn R A) (k : definedIn R B) :
    (A + B).map (val φ) = A.map (val φ) + B.map (val φ) := by
  ext i j
  rw [Matrix.map_apply,Matrix.add_apply,Matrix.add_apply,Matrix.map_apply,Matrix.map_apply,
    eval φ (R.add_mem (h _ _) (k _ _)),eval φ (h _ _),eval φ (k _ _)]
  exact map_add φ (⟨_,h i j⟩ : R) (⟨_,k i j⟩ : R)

private theorem vertex {X : VertexMaps a b L} (h : vertexSet X ⊆ R) (v) :
    definedIn R (X v) := fun i j => h ⟨⟨v,i,j⟩,rfl⟩

private def specialization (hp : Constant K P) (d : Decomposition P a c)
    (hi : vertexSet d.i ⊆ R) (hp' : vertexSet d.p ⊆ R)
    (hj : vertexSet d.j ⊆ R) (hq : vertexSet d.q ⊆ R) :
    Decomposition P a c where
  i v := (d.i v).map (val φ)
  p v := (d.p v).map (val φ)
  j v := (d.j v).map (val φ)
  q v := (d.q v).map (val φ)
  first v := by rw [← mul φ (vertex hp' _) (vertex hi _),d.first,Matrix.map_one _ (zero φ) (one φ)]
  second v := by rw [← mul φ (vertex hq _) (vertex hj _),d.second,Matrix.map_one _ (zero φ) (one φ)]
  zero v := by rw [← mul φ (vertex hq _) (vertex hi _),d.zero,Matrix.map_zero _ (zero φ)]
  total v := by
    rw [← mul φ (vertex hi _) (vertex hp' _),← mul φ (vertex hj _) (vertex hq _),
      ← add φ (mul_closed (vertex hi _) (vertex hp' _)) (mul_closed (vertex hj _) (vertex hq _)),
      d.total,Matrix.map_one _ (zero φ) (one φ)]
  lower e := by
    have me : definedIn R (P e) := by
      intro i j
      obtain ⟨z,hz⟩ := hp ⟨e,i,j⟩
      exact (show algebraMap K L z = P e i j from hz) ▸ R.algebraMap_mem z
    have e' : (P e).map (val φ) = P e := Matrix.ext fun i j => fixed φ (hp ⟨e,i,j⟩)
    rw [← e',← mul φ (vertex hq _) me,← mul φ (mul_closed (vertex hq _) me) (vertex hi _),
      d.lower,Matrix.map_zero _ (zero φ)]

end Reduction

open Reduction

theorem Decomposition.constant [Fintype ι] [IsAlgClosed K] (d : Decomposition P a c)
    (hp : Constant K P) :
    ∃ t : Decomposition P a c, Constant K t.sub ∧ Constant K t.quot := by
  let S := vertexSet d.i ∪ vertexSet d.p ∪ vertexSet d.j ∪ vertexSet d.q
  have hs : S.Finite := (((finite_vertexSet _).union (finite_vertexSet _)).union
    (finite_vertexSet _)).union (finite_vertexSet _)
  let R := Algebra.adjoin K S
  have : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨f,_⟩ := Independent.specialize_nonzero K (one_ne_zero (α := R))
  let φ := (Algebra.ofId K L).comp f
  let t := specialization φ hp d (fun _ h => Algebra.subset_adjoin (.inl (.inl (.inl h))))
    (fun _ h => Algebra.subset_adjoin (.inl (.inl (.inr h))))
    (fun _ h => Algebra.subset_adjoin (.inl (.inr h)))
    (fun _ h => Algebra.subset_adjoin (.inr h))
  let B := (Algebra.ofId K L).range
  have k (x : L) : val φ x ∈ B := by
    by_cases h : x ∈ R
    · rw [Reduction.eval φ h]
      exact ⟨f _,rfl⟩
    simp [val,h,B]
  have h (e) : definedIn B (P e) := fun i j => hp ⟨e,i,j⟩
  refine ⟨t,?_,?_⟩
  · rintro ⟨e,i,j⟩
    exact mul_closed (A := t.p _ * P e) (B := t.i _) (mul_closed (fun _ _ => k _) (h e))
      (fun _ _ => k _) i j
  rintro ⟨e,i,j⟩
  exact mul_closed (A := t.q _ * P e) (B := t.j _) (mul_closed (fun _ _ => k _) (h e))
    (fun _ _ => k _) i j

end ThreePlane.Exchange.Obstruction
