module

public import Schubert.StaircaseRank

@[expose] public section

/-!
# Projective tuples and unmarked transverse solutions

Allow a different coordinate change on each input. Columns are
unchanged up to individual nonzero scalars precisely when the associated
solution plane is unchanged.
-/

noncomputable section
namespace Schubert.Staircase
open Module Intrinsic

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [Fintype ι]
  {k m : ℕ} {a : ι → ℕ}
  (Q : ι → Submodule K W) (P : ι → Submodule K V)
  (A : ι → W →ₗ[K] V)

def columns (X : ι → W) : ι → V := fun i => A i (X i)

abbrev Tuples (k : ℕ) :=
  {X : ι → W // (∀ i, X i ≠ 0) ∧ (∀ i, X i ∈ Q i) ∧
    finrank K (Submodule.span K (Set.range (columns A X))) ≤ k}

variable (inj : ∀ i, Function.Injective (A i)) (image : ∀ i, (Q i).map (A i) = P i)
  (hm : 0 < m) (ambient : finrank K V = k + m)
  (rank : ∀ i, finrank K (P i) + a i = m + 1) (total : ∑ i, a i = k * m)
  (reg : ∀ H : Solutions k P, Regular H.val P)

omit [FiniteDimensional K V] [Fintype ι] in
include inj in
theorem columns_ne (X : Tuples Q A k) (i : ι) : columns A X.val i ≠ 0 :=
  fun h => X.property.1 i (inj i (h.trans (map_zero _).symm))

omit [FiniteDimensional K V] [Fintype ι] in
include image in
theorem columns_mem (X : Tuples Q A k) (i : ι) : columns A X.val i ∈ P i := by
  rw [← image i]
  exact ⟨_,X.property.2.1 i,rfl⟩

include inj image hm ambient rank total reg

def space (X : Tuples Q A k) : Solutions k P :=
  ⟨Submodule.span K (Set.range (columns A X.val)),
   rank_exact hm ambient rank total reg _ (columns_ne Q A inj X)
    (columns_mem Q P A image X) X.property.2.2,
   fun i => ⟨_,columns_mem Q P A image X i,Submodule.subset_span ⟨i,rfl⟩,
    columns_ne Q A inj X i⟩⟩

theorem space_surjective :
    Function.Surjective (space Q P A inj image hm ambient rank total reg) := by
  intro H
  have exists_col (i : ι) : ∃ x, x ≠ 0 ∧ x ∈ Q i ∧ A i x ∈ H.val := by
    obtain ⟨v,hp,hh,hn⟩ := H.property.2 i
    rw [← image i] at hp
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hp
    exact ⟨x,fun h => hn (by rw [h,map_zero]),hx,hh⟩
  choose X nz mem hit using exists_col
  have le : Submodule.span K (Set.range (columns A X)) ≤ H.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hit i
  let x : Tuples Q A k := ⟨X,nz,mem,(Submodule.finrank_mono le).trans H.property.1.le⟩
  refine ⟨x,Subtype.ext (Submodule.eq_of_le_of_finrank_eq le ?_)⟩
  exact (space Q P A inj image hm ambient rank total reg x).property.1.trans H.property.1.symm

theorem space_eq_iff (X Y : Tuples Q A k) :
    space Q P A inj image hm ambient rank total reg X =
      space Q P A inj image hm ambient rank total reg Y ↔
      ∀ i, ∃ c : K, c ≠ 0 ∧ X.val i = c • Y.val i := by
  let f := space Q P A inj image hm ambient rank total reg
  have mem (Z : Tuples Q A k) (i : ι) : columns A Z.val i ∈ (f Z).val :=
    Submodule.subset_span ⟨i,rfl⟩
  constructor
  · intro he i
    have line := regular_lines (reg (f Y)) (f Y).property.2 ambient (f Y).property.1 rank total i
    have eq : Submodule.span K {columns A Y.val i} = (f Y).val ⊓ P i :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨mem Y i,columns_mem Q P A image Y i⟩)
        (by rw [finrank_span_singleton (columns_ne Q A inj Y i),line])
    change f X = f Y at he
    have h : columns A X.val i ∈ Submodule.span K {columns A Y.val i} := by
      rw [eq,← he]
      exact ⟨mem X i,columns_mem Q P A image X i⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    refine ⟨c,fun h => columns_ne Q A inj X i (by rw [← hc,h,zero_smul]),inj i ?_⟩
    rw [map_smul]
    exact hc.symm
  · intro eq
    refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_
      ((f X).property.1.trans (f Y).property.1.symm))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,_,hc⟩ := eq i
    change A i (X.val i) ∈ (f Y).val
    rw [hc,map_smul]
    exact Submodule.smul_mem _ _ (mem Y i)

end Schubert.Staircase
