module

public import Schubert.PenFlagOpen
public import Schubert.PenZariskiPolynomial

@[expose] public section

/-!
# Independent ambient frames for flags

Take a separate matrix for each bound and for each fixed input plane.
The subspace of admissible matrices is cut out by full rank in each
factor and inclusion of the lower range in the upper one. No columns
are shared between the two bound matrices.
-/

noncomputable section
namespace Schubert.PenZariski
open PenFlag FrameMap Intrinsic Module LinearMap MvPolynomial

abbrev Frames (K α β : Type) [Field K] [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :=
  ((Fin (Fintype.card β - a i) → K) →ₗ[K] Ambient K α β) × FrameData K α β a i

variable {K α β ι : Type} [Field K] [Fintype β] {a : ι → ℕ} {i : ι}

/-- Three independent full-rank tests, with the sole compatibility
condition imposed on the ranges of the two bound matrices. -/
structure Admissible (D : Frames K α β a i) : Prop where
  lower : Function.Injective D.1
  upper : Function.Injective D.2.1
  fixed : ∀ j, Function.Injective (D.2.2 j)
  nested : range D.1 ≤ range D.2.1

/-- The tuple of actual subspaces spanned by these matrices. -/
def flag (D : Frames K α β a i) (h : Admissible D) : Flag K α β a i where
  lo := range D.1
  hi := range D.2.1
  fixed j := range (D.2.2 j)
  dim_lo := by rw [finrank_range_of_inj h.lower,finrank_pi,Fintype.card_fin]
  dim_hi := by
    rw [finrank_range_of_inj h.upper,finrank_prod,finrank_prod,finrank_self,
      finrank_pi,Fintype.card_fin]
    omega
  lt := by
    refine lt_of_le_of_ne h.nested (fun eq => ?_)
    have dims := congrArg (fun P : Submodule K (Ambient K α β) => finrank K P) eq
    rw [finrank_range_of_inj h.lower,finrank_range_of_inj h.upper,finrank_prod,
      finrank_prod,finrank_self] at dims
    omega
  dim_fixed j := by
    rw [finrank_range_of_inj (h.fixed j),finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]

/-- The inverse image is relatively Zariski open on the admissible
matrices. Test a principal neighborhood in any linear coordinate system
on the entire product of matrix spaces. -/
def MatrixOpen (U : Set (Flag K α β a i)) : Prop :=
  ∀ (J : Type) [Fintype J] (e : Frames K α β a i ≃ₗ[K] (J → K))
    (D : Frames K α β a i) (h : Admissible D), flag D h ∈ U →
    ∃ p : MvPolynomial J K, aeval (e D) p ≠ 0 ∧
      ∀ (E : Frames K α β a i) (k : Admissible E), aeval (e E) p ≠ 0 → flag E k ∈ U

/-- An adapted frame gives an admissible pair by taking its tail as the
lower matrix. The operation is linear on the whole coefficient space. -/
def duplicate (i : ι) : (Coeff α β a → K) →ₗ[K] Frames K α β a i :=
  let P := readFrames (K:=K) (α:=α) (β:=β) (a:=a) i
  { toFun q := (tail (P q).1,P q)
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }

theorem duplicate_admissible (x v : TgtIdx α β a → K) (h : Adapted i x v) :
    Admissible (duplicate (a:=a) i (Sum.elim x v)) := by
  refine ⟨tail_injective h.1,h.1,fun j => h.2 _ j.property,?_⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨(0,0,w),rfl⟩

theorem duplicate_flag (x v : TgtIdx α β a → K) (h : Adapted i x v) :
    flag (duplicate i (Sum.elim x v)) (duplicate_admissible x v h) = flagOf i x v h := rfl

variable [Fintype α] [Fintype ι]

theorem MatrixOpen.openFlags {U : Set (Flag K α β a i)} (u : MatrixOpen U) :
    OpenFlags U := by
  classical
  let e := (finBasis K (Frames K α β a i)).equivFun
  let T := duplicate (K:=K) (α:=α) (β:=β) (a:=a) i
  intro x v h hx
  obtain ⟨p,hp,ok⟩ := u _ e _ (duplicate_admissible x v h) hx
  obtain ⟨q,hq⟩ := pull_linear (e.toLinearMap.comp T) p
  refine ⟨q,by rw [hq]; exact hp,?_⟩
  intro y w g hy
  rw [hq] at hy
  exact ok _ (duplicate_admissible y w g) hy

end Schubert.PenZariski
