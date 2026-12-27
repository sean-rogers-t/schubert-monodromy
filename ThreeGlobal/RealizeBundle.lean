module

public import ThreeGlobal.RealizeDescription
public import ThreeGlobal.RealizeComposition

/-!
# Inner actions and decompositions over a fixed outer configuration
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

open Wreath Module Submodule

variable {I F : Type} [Field F] {N j : ℕ} {a : ι → Fin k → ℕ} {g : Frames L ι n N}
  {A : I → Space E n N} {M : Space E n N} {b : Vector E n →ₗ[E] Vector E (n+(N+N))}
  {o : I ≃ Outer g j}

abbrev extra (N j : ℕ) := (N-j)+(N-j)

abbrev ShortRing (E ι : Type) [Field E] (n N j : ℕ) :=
  ParameterRing E ι (Fin (extra N j+n)) (n+(N+N))

abbrev ShortValues (L ι : Type) (n N j : ℕ) := Short L ι (n+(N+N)) (extra N j+n)

def FrontFlags (g : Frames L ι n N) (j : ℕ) (y : ShortValues L ι n N j) : Prop :=
  ∀ i t, t ≤ extra N j+n → flag (g (.inr i)) t = columnFlag y i {u | u.val < t}

variable {w : ShortRing E ι n N j →+* L}

theorem inner_points [Fintype ι] (s : Shape a n m) (flags : FrontFlags g j (entriesAt w))
    (eqA : ∀ i, planeOver (constants w) (A i) = (o i).val)
    (eqM : planeOver (constants w) M = residual (inputs g))
    (i : I) (D : Space L n N) :
    Projected w (A i) M (paddedSteps n (extra N j) m a) lowerRanks k D ↔
      Inside g a m j (o i).val D := by
  have eq (v : ι) (r : Fin k) : projected g j (o i).val v (prescribedPivots m (a v) r) =
      overProjection w (A i) M v (paddedSteps n (extra N j) m a v r) := by
    have le : extra N j+prescribedPivots m (a v) r ≤ extra N j+n := by
      have := s.size
      unfold prescribedPivots
      omega
    unfold projected overProjection induced
    rw [flags v _ le,eqM,eqA]
    rfl
  constructor
  · intro h
    refine ⟨h.le.trans_eq eqM,h.dim,fun v r => ?_⟩
    rw [eq]
    exact h.rows v r
  intro h
  refine ⟨h.le.trans_eq eqM.symm,h.dim,fun v r => ?_⟩
  rw [← eq]
  exact h.rows v r

structure Bundle (K E : Type) [Field K] [Field E] [Algebra K L] [Algebra E L]
    (o : I ≃ Outer g j) (a : ι → Fin k → ℕ) (m : ℕ) (y : ShortValues L ι n N j)
    (e : ∀ i, Geo K n m a ≃ Inner g a m j (o i)) : Prop where
  regular : Regular g j
  transport : ∀ (τ : L ≃ₐ[K] L), (∀ i, τ (y i) = y i) →
    conjugatePlane τ (residual (inputs g)) = residual (inputs g) →
    ∀ i r, conjugatePlane τ (o i).val = (o r).val →
    ∃ σ, ∀ P, (e r (geometricAction K n m a σ P)).val = conjugatePlane τ (e i P).val
  vertical : ∀ p : I → GalCell K ι n, ∃ τ : L ≃ₐ[K] L,
    (∀ c, τ (algebraMap E L c) = algebraMap E L c) ∧ (∀ i, τ (y i) = y i) ∧
      ∀ i P, (e i (geometricAction K n m a (p i) P)).val = conjugatePlane τ (e i P).val

variable [Algebra E L]

theorem reflect_disjoint {X Y : Submodule E (Vector E d)}
    (h : Disjoint (planeOver (algebraMap E L) X) (planeOver (algebraMap E L) Y)) :
    Disjoint X Y := by
  change Disjoint (fieldImage (Algebra.ofId E L) X) (fieldImage (Algebra.ofId E L) Y) at h
  apply disjoint_iff.mpr
  apply finrank_eq_zero.mp
  rw [← fieldImage_finrank (Algebra.ofId E L),image_inf,disjoint_iff.mp h,finrank_bot]

theorem reflect_apart (pos : Position (inputs g))
    (eqA : ∀ i, planeOver (algebraMap E L) (A i) = (o i).val)
    (eqM : planeOver (algebraMap E L) M = residual (inputs g))
    (i r : I) (ne : i ≠ r) : ¬ A r ≤ A i ⊔ M := by
  intro h
  have ne' : (o i).val ≠ (o r).val := fun e => ne (o.injective (Subtype.ext e))
  apply intervals_separated pos (o i).property (o r).property ne'
  rw [← eqA,← eqA,← eqM]
  have h' := fieldImage_mono (Algebra.ofId E L) h
  rw [image_sup] at h'
  exact h'

variable [Algebra F L] [Algebra K E] [IsScalarTower K E L] [Algebra E F] [IsScalarTower E F L]
  [Algebra (ShortRing E ι n N j) F] [IsFractionRing (ShortRing E ι n N j) F]
  [CharZero K] [IsAlgClosed K] [CharZero E] [IsAlgClosed E] [IsAlgClosure F L]
  [Fintype ι] [Fintype I]

theorem bundle (s : Shape a n m) (full : Full (geometricAction K n m a))
    (lo : 1 ≤ j) (le : j ≤ N)
    (hc : constants (genericMap (ShortRing E ι n N j) F L) = algebraMap E L)
    (flags : FrontFlags g j (entriesAt (genericMap (ShortRing E ι n N j) F L)))
    (pos : Position (inputs g))
    (eqA : ∀ i, planeOver (algebraMap E L) (A i) = (o i).val)
    (eqM : planeOver (algebraMap E L) M = residual (inputs g))
    (ib : Function.Injective b) (rb : b.range = M) {u : Fin n → Fin (n+(N+N))}
    (norm : ∀ v i, b v (u i) = v i) :
    ∃ e, Bundle K E o a m (entriesAt (genericMap (ShortRing E ι n N j) F L)) e := by
  classical
  let R := ShortRing E ι n N j
  let r := genericMap R F L
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero F := charZero_of_injective_ringHom (algebraMap E F).injective
  have : CharZero L := charZero_of_injective_ringHom (algebraMap E L).injective
  have dis (i) : Disjoint (A i) M := by
    apply reflect_disjoint (L := L)
    rw [eqA,eqM]
    exact pos.split.mono_left (o i).property.le
  have dim (i) : finrank E (A i) + (extra N j+n) = n+(N+N) := by
    rw [← planeOver_dim (L := L),eqA,(o i).property.dim]
    unfold extra
    omega
  choose p des act good using fun i => inner_description (K := K) s ib rb (dis i) (dim i) hc
  have eqA' (i) : planeOver (constants r) (A i) = (o i).val := by
    rw [show constants r = algebraMap E L from hc,eqA]
  have eqM' : planeOver (constants r) M = residual (inputs g) := by
    rw [show constants r = algebraMap E L from hc,eqM]
  let e := fun i => (p i).trans (Equiv.subtypeEquivRight (inner_points s flags eqA' eqM' i))
  refine ⟨e,⟨pos,?_⟩,?_,?_⟩
  · intro T hT v
    obtain ⟨i,hi⟩ := o.surjective ⟨T,hT⟩
    have he : T = planeOver (algebraMap E L) (A i) := (eqA i |>.trans (congrArg Subtype.val hi)).symm
    rw [he,flags v _ (le_refl _)]
    exact good i v
  · intro τ fix hm i l ha
    have hz : ∀ v, τ ∘ overMap L b v = overMap L b (τ ∘ v) := by
      apply normalized_fixed (normalized_over norm)
      rw [overMap_range ib,rb,eqM,hm]
    rw [← eqA',← eqA'] at ha
    exact (des i).transport (des l) τ fix hz ha
  intro t
  have small : Fintype.card (Fin (extra N j+n)) < n+(N+N) := by
    rw [Fintype.card_fin]
    unfold extra
    omega
  obtain ⟨τ,ht⟩ := independent_choices full small (reflect_apart pos eqA eqM) act t
  exact ⟨(τ.restrictScalars E).restrictScalars K,(τ.restrictScalars E).commutes,
    (parameter_base hc (τ.restrictScalars E)).mpr (fun z => τ.commutes z),ht⟩

end ThreePlane.Exchange.Realize
