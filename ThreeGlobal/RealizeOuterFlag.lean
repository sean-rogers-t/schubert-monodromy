module

public import ThreeGlobal.RealizeOuterSpread
public import ThreeGlobal.RealizeUnmix

/-!
# Intermediate flag steps of a generic square array

One unmixing preserves the entire parameter field and gives all prefix
spaces simultaneously. A prefix divided into two blocks has the sum
of their ranges as its space.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize.Spread

open ThreePlane.Frame Submodule

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n N d t : ℕ}

def columnPrefix (x : Short L ι d d) (i : ι) {t : ℕ} (ht : t ≤ d) : Mat L d t :=
  Matrix.of fun a b => x (i,Fin.castLE ht b,a)

theorem prefix_column (x : Short L ι d d) (i : ι) (ht : t ≤ d) :
    (columnPrefix x i ht).mulVecLin.range = columnFlag x i {j | j.val < t} := by
  rw [Matrix.range_mulVecLin,columnFlag]
  congr 1
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.castLE ht j,j.isLt,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨⟨j.val,hj⟩,rfl⟩

theorem prefix_pair {x : Short L ι d d} {i : ι} {A : Mat L d N} {B : Mat L d n}
    (ht : n+N ≤ d)
    (hA : ∀ (a : Fin d) (b : Fin N), x (i,⟨b.val,by omega⟩,a) = A a b)
    (hB : ∀ (a : Fin d) (b : Fin n), x (i,⟨N+b.val,by omega⟩,a) = B a b) :
    (columnPrefix x i ht).mulVecLin.range = A.mulVecLin.range ⊔ B.mulVecLin.range := by
  rw [prefix_column,columnFlag,Matrix.range_mulVecLin,Matrix.range_mulVecLin,
    ← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨j,hj,rfl⟩
    change j.val < n + N at hj
    by_cases h : j.val < N
    · exact Or.inl ⟨⟨j.val,h⟩,(funext fun a => hA a _).symm⟩
    let b : Fin n := ⟨j.val-N,by omega⟩
    have eq : j = (⟨N+b.val,by omega⟩ : Fin d) := Fin.ext (by dsimp [b]; omega)
    rw [eq]
    exact Or.inr ⟨b,(funext fun a => hB a b).symm⟩
  rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · exact ⟨⟨j.val,by omega⟩,show j.val < n+N by omega,funext fun a => hA a j⟩
  exact ⟨⟨N+j.val,by omega⟩,show N+j.val < n+N by omega,funext fun a => hB a j⟩

theorem unmix_square [Finite ι] [IsAlgClosed L] {x : Short L ι d d}
    (hx : AlgebraicIndependent K x) :
    ∃ y : Short L ι d d, AlgebraicIndependent K y ∧
      IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range x) ∧
      ∀ i t (ht : t ≤ d), flag (cellFrame y i) t = (columnPrefix x i ht).mulVecLin.range := by
  let g := LinearEquiv.refl L (Vector L d)
  have hg : RationalBasis K g := ⟨fun _ _ h => h,fun _ _ h => h⟩
  obtain ⟨y,hy,f,e⟩ := unmix hg le_rfl hx
  refine ⟨y,hy,f,fun i t ht => ?_⟩
  have fill_eq : fill y = y := front_fill le_rfl y
  rw [prefix_column,unmix_flag le_rfl hy e i ht,fill_eq]
  exact (Submodule.map_id _).symm

end ThreePlane.Exchange.Realize.Spread
