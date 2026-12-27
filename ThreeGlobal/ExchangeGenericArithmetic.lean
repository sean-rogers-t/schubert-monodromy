module

public import ThreeGlobal.ExchangeGenericTower
public import ThreeGlobal.ExchangeGenericSplitting
public import ThreeGlobal.ExchangeGenericDisjoint
public import ThreeGlobal.ExchangeConstants
public import ThreeGlobal.ExchangeBitsDetect
public import ThreeGlobal.ExchangeRecover
public import ThreeGlobal.UniformRealization

/-!
# Arithmetic classification and recovery for generic flags

A single shape for each full action works over all characteristic-zero
fields. The comparison is of the permutation images on the geometric
points. The ambient absolute Galois groups can differ.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K L ι : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)


section Classification

variable {G Ω : Type} [Group G] (π : G →* Equiv.Perm Ω)

/-- Uniform realization and the unrestricted forward classification. -/
theorem arithmetic_classification :
    Full π ↔
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (K : Type) [Field K] [CharZero K],
        0 < genericDegree K n m a ∧
        (∃ e, SameAction (geometricAction K n m a) π e) ∧
        ∃ e, SameAction (incidenceAction K n m a) π e := by
  constructor
  · intro h
    obtain ⟨ι,t,n,m,k,a,s,hk,hm,pos,all⟩ := Realize.realize_both h
    refine ⟨ι,t,n,m,k,a,s,hk,hm,pos,fun K _ _ => ?_⟩
    obtain ⟨⟨_,g⟩,⟨_,i⟩⟩ := all (AlgebraicClosure K)
    obtain ⟨_,hg,_⟩ := flag_constants K (AlgebraicClosure K) s
    obtain ⟨_,hi,_⟩ := incidence_constants K (AlgebraicClosure K) s
    have f := h.transfer (hg.trans g).symm
    exact ⟨Nat.card_pos_iff.mpr ⟨f.nonempty,f.finite⟩,⟨_,hg.trans g⟩,⟨_,hi.trans i⟩⟩
  rintro ⟨ι,t,n,m,k,a,s,_,_,_,all⟩
  obtain ⟨hd,⟨_,hg⟩,_⟩ := all ℚ
  exact (arithmetic_full s hd).1.transfer hg

/-- Occurrence over a specified field, allowing the one-point fiber. -/
theorem arithmetic_occurs_iff (K : Type) [Field K] [CharZero K] :
    (∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < genericDegree K n m a ∧
      ((∃ e, SameAction (geometricAction K n m a) π e) ∨
       ∃ e, SameAction (incidenceAction K n m a) π e)) ↔ Full π := by
  constructor
  · rintro ⟨ι,t,n,m,k,a,s,hd,⟨_,h⟩|⟨_,h⟩⟩
    · exact (arithmetic_full s hd).1.transfer h
    exact (arithmetic_full s hd).2.transfer h
  intro h
  obtain ⟨ι,t,n,m,k,a,s,_,_,_,all⟩ := (arithmetic_classification π).mp h
  exact ⟨ι,t,n,m,k,a,s,(all K).1,.inl (all K).2.1⟩

private theorem finite_action {H Q Ψ : Type} [Group H] [Group Q]
    (u : Q →* Equiv.Perm Ψ) (e : H ≃* u.range) :
    Function.Injective (u.range.subtype.comp e.toMonoidHom) ∧
      SameAction (u.range.subtype.comp e.toMonoidHom) u (Equiv.refl Ψ) := by
  refine ⟨fun _ _ h => e.injective (Subtype.ext h),fun h => ?_,fun g => ?_⟩
  · obtain ⟨g,hg⟩ := u.rangeRestrict_surjective (e h)
    refine ⟨g,fun x => ?_⟩
    exact congrArg (fun r : u.range => r.val x) hg.symm
  exact ⟨e.symm (u.rangeRestrict g),fun x =>
    congrArg (fun r : u.range => r.val x) (e.apply_symm_apply _)⟩

/-- Each allowed permutation image occurs faithfully as the action of
a finite Galois group over the rational function field of flag entries.
The same partitions work for all characteristic-zero ground fields.
There are no extra algebraic constants in this extension. -/
theorem arithmetic_regular_realization (h : Full π) :
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (K : Type) [Field K] [CharZero K],
        let F := CellField K ι n
        let E := Generic K ι n
        let u := geometricAction K n m a
        let A := IntermediateField.fixedField u.ker
        0 < genericDegree K n m a ∧ FiniteDimensional F A ∧ IsGalois F A ∧
          (∀ z : E, z ∈ A → IsAlgebraic K z → z ∈ Set.range (algebraMap K E)) ∧
          ∃ ψ : (A ≃ₐ[F] A) →* Equiv.Perm ↥(solutions (geometricCell K ι n) a m),
            Function.Injective ψ ∧ (∃ e, SameAction ψ π e) ∧
            ∀ (σ : E ≃ₐ[F] E), ∃ τ : A ≃ₐ[F] A, ψ τ = u σ ∧
              ∀ x : A, (τ x).val = σ x.val := by
  obtain ⟨ι,t,n,m,k,a,s,hk,hm,pos,all⟩ := (arithmetic_classification π).mp h
  refine ⟨ι,t,n,m,k,a,s,hk,hm,pos,fun K _ _ => ?_⟩
  obtain ⟨hd,⟨_,g⟩,_⟩ := all K
  obtain ⟨fin,gal,_,e,act⟩ := arithmetic_splitting (K := K) s
  obtain ⟨inj,same⟩ := finite_action (geometricAction K n m a) e
  refine ⟨hd,fin,gal,fun z hz ha => (arithmetic_regular s z).mp ⟨hz,ha⟩,
    _,inj,⟨_,same.trans g⟩,fun σ => ⟨_,?_,act σ⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply _)

end Classification

/-- Degree of the common splitting field from one ordered row. -/
theorem arithmetic_splitting_degree (P : ↥(solutions (geometricCell K ι n) a m))
    {xs : List (ℕ × ℕ)} (h : decodeCounts (flagCounts s P) = some xs) :
    Module.finrank (CellField K ι n)
      ↥(IntermediateField.fixedField (geometricAction K n m a).ker) = towerOrder xs :=
  (arithmetic_splitting (K := K) s).2.2.1.trans ((arithmetic_decode_flags s P xs).mp h).order


/-- Decoding the ordered row yields the exact number of additional
triple ranks for the labeled test, on both point sets. -/
theorem arithmetic_rank_queries (P : ↥(solutions (geometricCell K ι n) a m)) :
    ∃ xs, decodeCounts (flagCounts s P) = some xs ∧
      Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      (geometricAction K n m a).range.relIndex (pairRanks flagPlane) = 2 ^ mirrorCount xs ∧
      (incidenceAction K n m a).range.relIndex (pairRanks incidentPlane) = 2 ^ mirrorCount xs ∧
      SharpTests flagPlane (geometricAction K n m a) (mirrorCount xs) ∧
      SharpTree flagPlane (geometricAction K n m a) (mirrorCount xs) ∧
      SharpTests incidentPlane (incidenceAction K n m a) (mirrorCount xs) ∧
      SharpTree incidentPlane (incidenceAction K n m a) (mirrorCount xs) := by
  obtain ⟨xs,g,i,_⟩ := arithmetic_of_shape s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  obtain ⟨tests,trees⟩ := g.optimal flagPlane (flag_pair_closure s K)
    (arithmetic_flag_rank_table s)
  have both := i.optimal incidentPlane (incidence_pair_closure s K)
    (arithmetic_incidence_rank_table s)
  refine ⟨xs,(arithmetic_decode_flags s P xs).mpr g,g,i,?_,?_,tests,trees,both⟩
  · rw [← flag_pair_closure s,g.pair_index]
  rw [← incidence_pair_closure s,i.pair_index]

/-- Compare two generic problems over possibly unrelated fields. -/
theorem arithmetic_recovery {κ : Type} [Fintype κ]
    {l o h : ℕ} {b : κ → Fin l → ℕ} (t : Shape b o h)
    (P : ↥(solutions (geometricCell K ι n) a m))
    (Q : ↥(solutions (geometricCell L κ o) b h)) :
    let π := geometricAction K n m a
    let ρ := geometricAction L o h b
    ∃ xs ys, Tower π xs ∧ Tower ρ ys ∧
      ((∃ e, SameAction π ρ e) ↔ flagCounts s P = flagCounts t Q) ∧
      ((∃ e, SameAction π ρ e) ↔ ∃ f, PartitionData π ρ f) ∧
      ((∃ e, SameAction π ρ e) ↔ (∃ f, PairData π ρ f) ∧ imageOrder π = imageOrder ρ) ∧
      ((∃ e, PairData π ρ e) ↔ expandSix xs = expandSix ys) ∧
      Nat.card {zs // Alternative π zs} = 2 ^ ambiguityCount (expandSix xs) := by
  obtain ⟨xs,u,_,p⟩ := arithmetic_of_shape s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  obtain ⟨ys,v,_,q⟩ := arithmetic_of_shape t (Nat.card_pos_iff.mpr
    ⟨⟨Q⟩,(geometric_cell_finite L t).1⟩)
  exact ⟨xs,ys,u,v,by rw [p,q,u.counts_classify v],u.full.same_iff_partitionData v.full,
    u.full.same_iff_pairs_order v.full,u.pairData_iff v,u.alternative_count⟩

end ThreePlane.Place
