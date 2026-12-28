module

public import ThreeGlobal.ExchangeSimplifyDirection
public import ThreeGlobal.ExchangeSimplifyFlags

/-!
# Projected flags with different deleted steps at different labels

The first p columns keep their ranks. Every larger step contains the
common line and loses one dimension. This includes the two distinct
ways of obtaining the p-th step in the quotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Simplify.Common

open ThreePlane.Frame Realize Realize.Spread Module Submodule

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {p : ι → Fin (n+1)} {x : Short L ι (n+1) (n+1)}
  {g : ι → Frame L (Fin (n+1))} {h : ι → Frame L (Fin n)}
  {q : (Fin (n+1) → L) →ₗ[L] (Fin n → L)}

structure Quotient (g : ι → Frame L (Fin (n+1))) (h : ι → Frame L (Fin n))
    (p : ι → Fin (n+1)) (q : (Fin (n+1) → L) →ₗ[L] (Fin n → L)) : Prop where
  onto : Function.Surjective q
  initial : ∀ i t, t ≤ (p i).val → (flag (g i) t).map q = flag (h i) t
  later : ∀ i t, (p i).val ≤ t → t ≤ n → (flag (g i) (t+1)).map q = flag (h i) t
  common : ∀ w, InSteps g p w → q w = 0

theorem ker_rank (surj : Function.Surjective q) : finrank L q.ker = 1 := by
  have d := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at d
  omega

namespace Direction

abbrev reduced (D : Direction x p) : Short L ι n n := D.data ∘ Sum.inl

theorem col_project (D : Direction x p) (i : ι) (j : Fin n) :
    project D.v (col x i ((p i).succAbove j)) = col D.reduced i j := by
  funext r
  have e : idx p i (final p i) = p i := Fin.ext rfl
  simp [project,reduced,data,record,Realize.col,keep,e,D.one]

theorem lower (D : Direction x p) (gx : Presents x g)
    (hy : ∀ i t (ht : t ≤ n), flag (h i) t = (columnPrefix D.reduced i ht).mulVecLin.range)
    (i : ι) {t s : ℕ} (ht : t ≤ n) (hs : s ≤ n+1)
    (le : ∀ j : Fin n, j.val < t → ((p i).succAbove j).val < s) :
    flag (h i) t ≤ (flag (g i) s).map (project D.v) := by
  rw [hy _ _ ht,gx _ _ hs,prefix_column,prefix_column,columnFlag,columnFlag]
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  exact mem_map.mpr ⟨_,subset_span ⟨_,le j hj,rfl⟩,D.col_project i j⟩

theorem kernel (D : Direction x p) : (project D.v).ker = span L {D.v} := by
  have nz : D.v 0 ≠ 0 := D.one.trans_ne one_ne_zero
  symm
  apply eq_of_le_of_finrank_eq
  · exact span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr (project_zero nz)))
  have ne : D.v ≠ 0 := fun e => nz (congrFun e 0)
  rw [finrank_span_singleton ne,ker_rank (project_onto _)]

theorem initial (D : Direction x p) (gx : Presents x g)
    (hy : ∀ i t (ht : t ≤ n), flag (h i) t = (columnPrefix D.reduced i ht).mulVecLin.range)
    (i : ι) (t : ℕ) (le : t ≤ (p i).val) :
    (flag (g i) t).map (project D.v) = flag (h i) t := by
  symm
  apply eq_of_le_of_finrank_le
  · apply D.lower gx hy i (by omega) (by omega)
    intro j hj
    rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < p i from Fin.lt_def.mpr (lt_of_lt_of_le hj le))]
    exact hj
  apply (Submodule.finrank_map_le _ _).trans
  rw [flag_dim,flag_dim]
  omega

theorem later (D : Direction x p) (gx : Presents x g)
    (hy : ∀ i t (ht : t ≤ n), flag (h i) t = (columnPrefix D.reduced i ht).mulVecLin.range)
    (i : ι) (t : ℕ) (ge : (p i).val ≤ t) (ht : t ≤ n) :
    (flag (g i) (t+1)).map (project D.v) = flag (h i) t := by
  symm
  apply eq_of_le_of_finrank_le
  · apply D.lower gx hy i ht (by omega)
    intro j hj
    by_cases lt : j.castSucc < p i
    · rw [Fin.succAbove_of_castSucc_lt _ _ lt,Fin.val_castSucc]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt lt),Fin.val_succ]
    omega
  have mem := (inSteps_iff gx).mpr ⟨_,D.rep⟩
  have ker : (project D.v).ker ≤ flag (g i) (t+1) := by
    rw [D.kernel]
    exact span_le.mpr (Set.singleton_subset_iff.mpr
      (flag_mono _ (Nat.succ_le_succ ge) (mem i)))
  have d := dim_map (project D.v) (flag (g i) (t+1))
  rw [inf_eq_right.mpr ker,ker_rank (project_onto _),flag_dim] at d
  rw [flag_dim]
  omega

theorem quotient [Fintype ι] (D : Direction x p) (gx : Presents x g)
    (hy : ∀ i t (ht : t ≤ n), flag (h i) t = (columnPrefix D.reduced i ht).mulVecLin.range)
    (free : AlgebraicIndependent K x) (tot : Total p) : Quotient g h p (project D.v) := by
  refine ⟨project_onto _,D.initial gx hy,D.later gx hy,fun w mem => ?_⟩
  have mv := (inSteps_iff gx).mpr ⟨_,D.rep⟩
  have sc : InSteps g p (w 0 • D.v) := fun i => Submodule.smul_mem _ _ (mv i)
  have eq := mem.unique sc gx free tot (by rw [Pi.smul_apply,smul_eq_mul,D.one,mul_one])
  rw [eq,map_smul,project_zero (D.one.trans_ne one_ne_zero),smul_zero]

end Direction

theorem Quotient.initial_rank (hq : Quotient g h p q) (Q : Submodule L (Fin n → L))
    {i : ι} {t : ℕ} (ht : t ≤ (p i).val) :
    finrank L ↥(Q.comap q ⊓ flag (g i) t) = finrank L ↥(Q ⊓ flag (h i) t) := by
  have d := dim_inf q Q (flag (g i) t)
  rw [hq.initial i t ht,flag_dim,flag_dim] at d
  omega

theorem Quotient.later_rank (hq : Quotient g h p q) (Q : Submodule L (Fin n → L))
    {i : ι} {t : ℕ} (lo : (p i).val ≤ t) (hi : t ≤ n) :
    finrank L ↥(Q.comap q ⊓ flag (g i) (t+1)) = finrank L ↥(Q ⊓ flag (h i) t) + 1 := by
  have d := dim_inf q Q (flag (g i) (t+1))
  rw [hq.later i t lo hi,flag_dim,flag_dim] at d
  omega

end ThreePlane.Exchange.Simplify.Common
