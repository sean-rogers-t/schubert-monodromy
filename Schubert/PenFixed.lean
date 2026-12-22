module

public import Schubert.PenMain

@[expose] public section

/-! # General choices of just the stationary inputs

Project the flag parameter space to the product with the moving index
omitted. A section fixes both bounds. On matrices this section is affine
linear. It gives a nonempty open without a universal choice of bases.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenZariski Module FrameMap Intrinsic MvPolynomial
open scoped Classical

abbrev Fixed (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :=
  {f : {j // j ≠ i} → Submodule ℂ (Ambient ℂ α β) //
    ∀ j, finrank ℂ (f j) = 1 + (Fintype.card β - a j.val)}

abbrev StationaryFrames (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :=
  ∀ j : {j // j ≠ i}, (ℂ × (Fin (Fintype.card β - a j.val) → ℂ)) →ₗ[ℂ] Ambient ℂ α β

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

def stationary (P : Flag ℂ α β a i) : Fixed α β a i := ⟨P.fixed,P.dim_fixed⟩

def fromMatrices (D : StationaryFrames α β a i) (h : ∀ j, Function.Injective (D j)) :
    Fixed α β a i :=
  ⟨fun j => LinearMap.range (D j),fun j => by
    rw [LinearMap.finrank_range_of_inj (h j),finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]⟩

def FixedOpen (U : Set (Fixed α β a i)) : Prop :=
  ∀ (J : Type) [Fintype J] (e : StationaryFrames α β a i ≃ₗ[ℂ] (J → ℂ))
    (D : StationaryFrames α β a i) (h : ∀ j, Function.Injective (D j)), fromMatrices D h ∈ U →
    ∃ p : MvPolynomial J ℂ, aeval (e D) p ≠ 0 ∧
      ∀ E k, aeval (e E) p ≠ 0 → fromMatrices E k ∈ U

variable [Fintype ι]

theorem FixedOpen.preimage {U : Set (Fixed α β a i)} (op : FixedOpen U) :
    MatrixOpen (stationary ⁻¹' U) := by
  intro J _ e D h hD
  let f := (finBasis ℂ (StationaryFrames α β a i)).equivFun
  obtain ⟨p,hp,good⟩ := op _ f D.2.2 h.fixed hD
  let T : (J → ℂ) →ₗ[ℂ] _ :=
    f.toLinearMap.comp ((LinearMap.snd ℂ _ _).comp
      ((LinearMap.snd ℂ _ _).comp e.symm.toLinearMap))
  obtain ⟨q,hq⟩ := pull_linear T p
  refine ⟨q,?_,fun E k hk => ?_⟩
  · simpa [hq,T] using (show aeval (f D.2.2) p ≠ 0 from hp)
  · apply good E.2.2 k.fixed
    simpa [hq,T] using hk

private theorem translate {J I : Type} [Fintype J] (T : (J → ℂ) →ₗ[ℂ] (I → ℂ))
    (c : I → ℂ) (p : MvPolynomial I ℂ) :
    ∃ q : MvPolynomial J ℂ, ∀ z, aeval z q = aeval (T z + c) p := by
  let u : I → MvPolynomial I ℂ := fun j => X j + C (c j)
  obtain ⟨q,hq⟩ := pull_linear T (aeval u p)
  refine ⟨q,fun z => ?_⟩
  rw [hq,comp_aeval_apply]
  congr 2
  funext j
  simp [u]

/-- The projection forgetting the two bounds is open. -/
theorem stationary_open {U : Set (Flag ℂ α β a i)} (op : MatrixOpen U) :
    FixedOpen (stationary '' U) := by
  intro J _ e D h hD
  obtain ⟨P,hP,eq⟩ := hD
  obtain ⟨x,v,g,rfl⟩ := flagOf_surjective P
  let B := duplicate i (Sum.elim x v)
  have ok : Admissible B := duplicate_admissible x v g
  let F (E : StationaryFrames α β a i) : Frames ℂ α β a i := (B.1,B.2.1,E)
  have valid (E) (he : ∀ j, Function.Injective (E j)) : Admissible (F E) :=
    ⟨ok.lower,ok.upper,he,ok.nested⟩
  have eq' : flag (F D) (valid D h) = flagOf i x v g := by
    apply PenFlag.Flag.ext
    · rfl
    · rfl
    · exact congrArg Subtype.val eq.symm
  let f := (finBasis ℂ (Frames ℂ α β a i)).equivFun
  obtain ⟨p,hp,good⟩ := op _ f (F D) (valid D h) (by rwa [eq'])
  let L : StationaryFrames α β a i →ₗ[ℂ] Frames ℂ α β a i :=
    { toFun := fun E => (0,0,E)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  let T := f.toLinearMap.comp (L.comp e.symm.toLinearMap)
  obtain ⟨q,hq⟩ := translate T (f (F 0)) p
  have ev (E) : aeval (e E) q = aeval (f (F E)) p := by
    rw [hq]
    change aeval (f (L (e.symm (e E))) + f (F 0)) p = _
    rw [e.symm_apply_apply,← map_add]
    have t : L E + F 0 = F E := by
      change ((0,0,E) : Frames ℂ α β a i) + (B.1,B.2.1,0) = _
      exact Prod.ext (zero_add _) (Prod.ext (zero_add _) (add_zero _))
    rw [t]
  refine ⟨q,by rwa [ev],fun E k hk => ?_⟩
  rw [ev] at hk
  exact ⟨_,good _ (valid E k) hk,rfl⟩

/-- Use the bounds of P, discarding all its stationary planes. -/
def withStationary (F : Fixed α β a i) (P : Flag ℂ α β a i) : Flag ℂ α β a i :=
  {P with fixed := F.val, dim_fixed := F.property}

omit [Fintype ι] in
/-- Restriction to a fiber over a stationary tuple, expressed as a
cylinder in which the auxiliary stationary coordinates have no effect. -/
theorem freeze_open (F : Fixed α β a i) {U : Set (Flag ℂ α β a i)} (op : MatrixOpen U) :
    MatrixOpen (withStationary F ⁻¹' U) := by
  intro J _ e D h hD
  obtain ⟨x,v,g,hg⟩ := flagOf_surjective (withStationary F (flag D h))
  let B := duplicate i (Sum.elim x v)
  have ok : Admissible B := duplicate_admissible x v g
  have eq : (flag B ok).fixed = F.val := congrArg PenFlag.Flag.fixed hg
  let C (E : Frames ℂ α β a i) : Frames ℂ α β a i := (E.1,E.2.1,B.2.2)
  have valid (E) (k : Admissible E) : Admissible (C E) :=
    ⟨k.lower,k.upper,ok.fixed,k.nested⟩
  have same (E) (k : Admissible E) : flag (C E) (valid E k) = withStationary F (flag E k) :=
    PenFlag.Flag.ext rfl rfl eq
  obtain ⟨p,hp,good⟩ := op _ e (C D) (valid D h) (by rw [same]; exact hD)
  let L : Frames ℂ α β a i →ₗ[ℂ] Frames ℂ α β a i :=
    { toFun := fun E => (E.1,E.2.1,0)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  let T := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  obtain ⟨q,hq⟩ := translate T (e (C 0)) p
  have ev (E) : aeval (e E) q = aeval (e (C E)) p := by
    rw [hq]
    change aeval (e (L (e.symm (e E))) + e (C 0)) p = _
    rw [e.symm_apply_apply,← map_add]
    have t : L E + C 0 = C E :=
      Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))
    rw [t]
  refine ⟨q,by rwa [ev],fun E k hk => ?_⟩
  rw [ev] at hk
  change withStationary F (flag E k) ∈ U
  rw [← same]
  exact good _ (valid E k) hk

end Schubert.OneInput
