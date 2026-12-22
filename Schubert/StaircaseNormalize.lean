module

public import Schubert.StaircaseExistence

@[expose] public section

/-!
# Compact column representatives and the affine normalization
-/

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology Finset

variable {a : Fin s → ℕ} {C : Cells k m s} {K : Columns k m s} {L : Forms k m s}


def supports (X : Arr k m s) : Cells k m s :=
  fun i => univ.filter fun r => X i r ≠ 0

theorem in_supports {X : Arr k m s} {i r} :
    r ∈ supports X i ↔ X i r ≠ 0 := by simp [supports]

def Sphere (K : Columns k m s) : Set (Arr k m s) :=
  {X | Fits K X ∧ ∀ i, ‖X i‖ = 1}

theorem compact_sphere : IsCompact (Sphere K) := by
  have eq : Sphere K = Set.pi Set.univ (fun i =>
      (K i : Set _) ∩ Metric.sphere 0 1) := by
    ext X
    simp [Sphere,Fits,Set.mem_pi,forall_and]
  rw [eq]
  exact isCompact_univ_pi fun i => (isCompact_sphere _ _).inter_left
    (K i).isClosed_of_finiteDimensional

theorem low_smul {X : Arr k m s} {t : ℂ} (lo : Low t X) (f : Fin s → ℂ) :
    Low t (fun i => f i • X i) := by
  refine (Submodule.finrank_mono ?_).trans lo
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have eq : sX t (fun j => f j • X j) i = f i • sX t X i := by
    funext r
    simp [sX,mul_left_comm]
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem to_sphere {t : ℂ} (X : Admissible K t) :
    ∃ Y ∈ Sphere K, ColumnEq Y X.val ∧ Low t Y := by
  let f := fun i => (‖X.val i‖ : ℂ)⁻¹
  have n (i) : ‖X.val i‖ ≠ 0 := norm_ne_zero_iff.mpr (X.property.1 i)
  refine ⟨fun i => f i • X.val i,
    ⟨fun i => (K i).smul_mem _ (X.property.2.1 i),?_⟩,
    fun i => ⟨f i,by simp [f,n i],rfl⟩,low_smul X.property.2.2 f⟩
  intro i
  rw [norm_smul]
  simp [f,n i]

def normed (L : Forms k m s) (X : Arr k m s) : Arr k m s :=
  fun i => (L i (X i))⁻¹ • X i

theorem normed_cont {X : Arr k m s} (hn : ∀ i, L i (X i) ≠ 0) :
    ContinuousAt (normed L) X := by
  apply continuousAt_pi.mpr
  intro i
  have c : ContinuousAt (fun Y : Arr k m s => Y i) X := (continuous_apply i).continuousAt
  have d : ContinuousAt (fun Y : Arr k m s => L i (Y i)) X :=
    (L i).continuous.continuousAt.comp c
  exact (d.inv₀ (hn i)).smul c

theorem normed_normal {X : Arr k m s} (h : Fits K X) (hn : ∀ i, L i (X i) ≠ 0) :
    Normalized K L (normed L X) :=
  ⟨fun i => (K i).smul_mem _ (h i),fun i => by simp [normed,hn i]⟩

theorem normalized_col {X Y : Arr k m s} (nx : Normalized K L X) (ny : Normalized K L Y)
    (e : ColumnEq X Y) : X = Y := by
  funext i
  obtain ⟨c,-,eq⟩ := e i
  have hc := nx.2 i
  rw [eq,map_smul,ny.2,smul_eq_mul,mul_one] at hc
  rw [eq,hc,one_smul]

theorem normalized_nonzero {X : Arr k m s} (nx : Normalized K L X) (i) : X i ≠ 0 := by
  intro hi
  have := nx.2 i
  rw [hi,map_zero] at this
  exact zero_ne_one this

end Schubert.Staircase
