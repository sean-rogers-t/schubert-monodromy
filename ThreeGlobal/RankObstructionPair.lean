module

public import ThreeGlobal.RankObstructionPencil
public import ThreeGlobal.RankObstructionTransfer
import ThreeGlobal.ExchangeExampleData

/-!
# Independent general families of an isotropic Schur dimension

An independent change to the arrows can be translated into a
direction outside the orbit differential. Any nonexceptional
constant in the pencil then gives a jointly independent pair.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

open Set Cardinal

variable {K : Type} [Field K] [Algebra K L] [CharZero K] [Fintype ι]

private theorem pencil_free {M A U : Family a L} {E : IntermediateField K L}
    (hm : AlgebraicIndependent K (values M))
    (me : ∀ i, values M i ∈ E) (ae : ∀ i, values A i ∈ E)
    (hu : AlgebraicIndependent E (values U)) {s : K} (hs : s ≠ 0) :
    AlgebraicIndependent K (Sum.elim (values (algebraMap K L s • M))
      (values (algebraMap K L s • M + (U + A)))) := by
  classical
  let : Fintype (Index a) := Fintype.ofFinite _
  let t := algebraMap K L s
  have ht : t ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hs
  apply Four.Data.independent_iff.mpr
  intro z
  obtain ⟨D,hD⟩ := Four.Data.independent_iff.mp hm (fun i => z (.inl i) / t)
  have hd (i) : D (t * values M i) = z (.inl i) := by
    rw [D.leibniz,hD,show D t = 0 from D.map_algebraMap _,smul_zero,add_zero,smul_eq_mul,
      mul_div_cancel₀ _ ht]
  obtain ⟨F,hF⟩ := Four.Data.independent_iff.mp hu (fun i =>
    z (.inr i) - D (t * values M i + (values U i + values A i)))
  have fm (i) : F (t * values M i) = 0 :=
    F.map_algebraMap (⟨_,E.mul_mem (E.algebraMap_mem' s) (me i)⟩ : E)
  have fa (i) : F (values A i) = 0 := F.map_algebraMap (⟨_,ae i⟩ : E)
  refine ⟨D + F.restrictScalars K,?_⟩
  rintro (i|i)
  · change D (t * values M i) + F (t * values M i) = _
    rw [hd,fm,add_zero]
  change D (t * values M i + (values U i + values A i)) +
    F (t * values M i + (values U i + values A i)) = _
  rw [map_add F,map_add F,fm,fa,hF,zero_add,add_zero,add_sub_cancel]

private theorem free_perp (big : ℵ₀ ≤ Algebra.trdeg K L)
    {M : Family a L} (ha : Live a) (hs : Schur M) (hq : euler (asInt a) (asInt a) = 0)
    (hm : AlgebraicIndependent K (values M)) :
    ∃ P Q : Family a L, AlgebraicIndependent K (Sum.elim (values P) (values Q)) ∧ Perp P Q := by
  obtain ⟨Z,hz⟩ := hs.outside ha hq
  let x := Sum.elim (values M) (values Z)
  let E := IntermediateField.adjoin K (range x)
  obtain ⟨u,hu⟩ := fresh_over (Index a) big x
  let U : Family a L := fun e => Matrix.of fun i j => u ⟨e,i,j⟩
  obtain ⟨A,ae,hw⟩ : ∃ A : Family a L, (∀ i, values A i ∈ E) ∧
      U + A ∉ LinearMap.range (delta M M) := by
    by_cases h : U ∈ LinearMap.range (delta M M)
    · refine ⟨Z,fun i => IntermediateField.subset_adjoin K _ ⟨.inr i,rfl⟩,?_⟩
      exact fun e => hz (by simpa only [add_sub_cancel_left] using (LinearMap.range _).sub_mem e h)
    exact ⟨0,fun _ => E.zero_mem,by simpa only [add_zero]⟩
  obtain ⟨S,hS,hp⟩ := hs.pencil ha hq hw
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨s,ss⟩ := ((hS.preimage (algebraMap K L).injective.injOn).insert 0).exists_notMem
  have me (i) : values M i ∈ E := IntermediateField.subset_adjoin K _ ⟨.inl i,rfl⟩
  exact ⟨_,_,pencil_free (U := U) hm me ae hu (fun e => ss (Or.inl e)),
    hp _ (fun e => ss (Or.inr e))⟩

theorem independent_pair [IsAlgClosed L] (big : ℵ₀ ≤ Algebra.trdeg K L)
    {M P Q : Family a L} (ha : Live a) (hs : Schur M) (hq : euler (asInt a) (asInt a) = 0)
    (hm : General K M) (hi : AlgebraicIndependent K (Sum.elim (values P) (values Q))) :
    Function.Surjective (delta P Q) := by
  obtain ⟨g,hg⟩ := hm
  obtain ⟨U,V,h,huv⟩ := free_perp big ha (hs.rebased g) hq hg
  obtain ⟨σ,e⟩ := match_parameters h hi
  have eq : twist σ U = P := by
    funext t
    ext i j
    exact e (.inl ⟨t,i,j⟩)
  have eq' : twist σ V = Q := by
    funext t
    ext i j
    exact e (.inr ⟨t,i,j⟩)
  rw [← eq,← eq']
  exact twist_surj huv.2 σ

end ThreePlane.Exchange.Obstruction
