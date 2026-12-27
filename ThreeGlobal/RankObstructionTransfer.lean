module

public import ThreeGlobal.RankObstructionGauge

/-!
# Transport of morphisms and the Schur condition
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {K : Type} [Field K] [Algebra K L]
  {M : Family a L} {N : Family b L} {X : VertexMaps a b L}

def twistMap (σ : L ≃ₐ[K] L) (X : VertexMaps a b L) : VertexMaps a b L :=
  fun v => (X v).map σ

theorem Intertwines.twisted (h : Intertwines M N X) (σ : L ≃ₐ[K] L) :
    Intertwines (twist σ M) (twist σ N) (twistMap σ X) := by
  intro e
  rw [twistMap,twist,twist,twistMap,← Matrix.map_mul,← Matrix.map_mul,h e]

theorem untwistMap (σ : L ≃ₐ[K] L) (X : VertexMaps a b L) :
    twistMap σ.symm (twistMap σ X) = X := by
  funext v
  ext i j
  exact σ.symm_apply_apply _

theorem twistMap_zero (σ : L ≃ₐ[K] L) : twistMap σ (0 : VertexMaps a b L) = 0 := by
  funext v
  exact Matrix.map_zero _ (map_zero σ)

theorem twistMap_ne (σ : L ≃ₐ[K] L) (h : X ≠ 0) : twistMap σ X ≠ 0 := by
  intro e
  apply h
  rw [← untwistMap σ X,e,twistMap_zero]

theorem Schur.rebased (h : Schur M) (g : Frames a L) : Schur (rebase g M) := by
  intro X hx
  obtain ⟨t,ht⟩ := h _ ((rebase_inv_intertwines g M).comp (hx.comp (rebase_intertwines g M)))
  refine ⟨t,?_⟩
  funext v
  have e : ((g v)⁻¹).val * (X v * (g v).val) = t • (1 : Matrix (Fin (a v)) _ L) :=
    congrFun ht v
  have e' := congrArg (fun A => (g v).val * A * ((g v)⁻¹).val) e
  rw [← Matrix.mul_assoc (g v).val,Units.mul_inv,Matrix.one_mul,Matrix.mul_assoc,Units.mul_inv,
    Matrix.mul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Units.mul_inv] at e'
  exact e'

theorem twist_surj {M N : Family a L} (h : Function.Surjective (delta M N))
    (σ : L ≃ₐ[K] L) : Function.Surjective (delta (twist σ M) (twist σ N)) := by
  intro U
  obtain ⟨X,hx⟩ := h (twist σ.symm U)
  refine ⟨twistMap σ X,?_⟩
  have eq : twist σ (delta M N X) = U := by
    rw [hx]
    exact untwist σ.symm U
  rw [← eq]
  funext e
  rw [delta_apply,twist,twist,twist,twistMap,twistMap,delta_apply,
    Matrix.map_sub σ (map_sub σ),Matrix.map_mul, Matrix.map_mul]

theorem match_families [IsAlgClosed L] [Fintype ι] {M N : Family a L}
    (h : AlgebraicIndependent K (values M)) (k : AlgebraicIndependent K (values N)) :
    ∃ σ : L ≃ₐ[K] L, twist σ M = N := by
  obtain ⟨σ,e⟩ := match_parameters h k
  refine ⟨σ,?_⟩
  funext t
  ext i j
  exact e ⟨t,i,j⟩

end ThreePlane.Exchange.Obstruction
