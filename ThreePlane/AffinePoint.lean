module

public import ThreePlane.Affine
public import ThreePlane.MinorFirst
public import ThreePlane.LocalLength

/-!
Points of the unreduced polynomial chart and their nonzero dual-number
velocities. This gives the converse direction from a critical tangent
to a genuine nontrivial augmented algebra map.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module MvPolynomial LocalLength

variable {L V I J τ : Type*} [Field L] [AddCommGroup V] [Module L V]
  {H : Submodule L V}

/-- A retraction from V to H, written as an endomorphism of V. -/
structure Retraction (H : Submodule L V) where
  p : End L V
  fixes : ∀ x ∈ H, p x = x
  lands : ∀ x, p x ∈ H

def retract (H : Submodule L V) : Retraction H :=
  let h := H.exists_isCompl.choose_spec
  ⟨H.projection _ h, fun x hx => Submodule.projection_apply_left h ⟨x,hx⟩,
    Submodule.projection_apply_mem h⟩

/-- The dual-number graph array for a normalized velocity. -/
def infinitesimal (H : Submodule L V) (T : End L V) :
    Dual L V →ₗ[L] H →ₗ[L] DualNumber L where
  toFun φ := {
    toFun := fun x => ⟨φ x, φ (T x)⟩
    map_add' := fun x y => TrivSqZeroExt.ext (map_add φ _ _)
      (by change φ (T (x.val+y.val)) = φ (T x) + φ (T y); rw [map_add, map_add])
    map_smul' := fun a x => TrivSqZeroExt.ext (map_smul φ _ _)
      (by change φ (T (a • x.val)) = a • φ (T x); rw [map_smul, map_smul])
  }
  map_add' _ _ := LinearMap.ext fun _ => TrivSqZeroExt.ext rfl rfl
  map_smul' _ _ := LinearMap.ext fun _ => TrivSqZeroExt.ext rfl rfl

variable (b : Basis I L (Dual L V)) (c : Basis J L H)
  (p : Retraction H) (U : τ → Submodule L V) (r : τ → ℕ)

theorem infinitesimal_relations [FiniteDimensional L V] (T : End L V)
    (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (ht : ∀ i, ∀ v ∈ H ⊓ U i, T v ∈ H ⊔ U i) :
    Relations p.p U r (infinitesimal H (T - p.p * T)) := by
  constructor
  · intro φ x
    apply TrivSqZeroExt.ext
    · exact congrArg φ (p.fixes _ x.property)
    change φ (p.p (T x - p.p (T x))) = 0
    rw [map_sub, p.fixes _ (p.lands (T x)), sub_self, map_zero]
  intro i φ hφ x
  have hT (v) (hv : v ∈ H ⊓ U i) : (T - p.p * T) v ∈ H ⊔ U i :=
    (H ⊔ U i).sub_mem (ht i v hv) ((le_sup_left : H ≤ H ⊔ U i) (p.lands _))
  exact firstMinor_eq_zero_of_rank_lt (x := fun j => (x j).val)
    (Nat.lt_succ_of_le (hr i)) hT hφ (fun j => (x j).property)

variable {A : Type*} [CommRing A] [Algebra L A]

def residueMap (q : A →ₐ[L] DualNumber L) : A →ₐ[L] L :=
  (TrivSqZeroExt.fstHom L L L).comp q

def tangentMap (q : A →ₐ[L] DualNumber L) : Dual L A where
  toFun x := (q x).snd
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

theorem tangent_first (q : A →ₐ[L] DualNumber L) : First (residueMap q) (tangentMap q) := by
  intro x y
  change (q (x*y)).snd = _
  rw [map_mul]
  rfl


variable [FiniteDimensional L V]

def pointJet (T : End L V) (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (ht : ∀ i, ∀ v ∈ H ⊓ U i, T v ∈ H ⊔ U i) :
    RingOf b c p.p U r →ₐ[L] DualNumber L :=
  descend b c p.p U r (infinitesimal_relations p U r T hr ht)

theorem jet_entry (T : End L V) (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (ht : ∀ i, ∀ v ∈ H ⊓ U i, T v ∈ H ⊔ U i) (φ : Dual L V) (x : H) :
    pointJet b c p U r T hr ht (universal b c p.p U r φ x) =
      (⟨φ x, φ (T x - p.p (T x))⟩ : DualNumber L) :=
  descend_apply b c p.p U r (infinitesimal_relations p U r T hr ht) φ x

theorem jet_nonzero (T : End L V) (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (ht : ∀ i, ∀ v ∈ H ⊓ U i, T v ∈ H ⊔ U i) (hne : action H T ≠ 0) :
    tangentMap (pointJet b c p U r T hr ht) ≠ 0 := by
  intro hz
  apply hne
  apply action_eq_zero.mpr
  intro v hv
  have he : T v - p.p (T v) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff L _).mp
    intro φ
    have hm := LinearMap.congr_fun hz (universal b c p.p U r φ ⟨v,hv⟩)
    change (pointJet b c p U r T hr ht (universal b c p.p U r φ ⟨v,hv⟩)).snd = 0 at hm
    rw [jet_entry] at hm
    exact hm
  exact (sub_eq_zero.mp he).symm ▸ p.lands (T v)

def origin (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i) :
    RingOf b c p.p U r →ₐ[L] L :=
  residueMap (pointJet b c p U r 0 hr (by intros; simp))

theorem residue_entry (T : End L V) (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (ht : ∀ i, ∀ v ∈ H ⊓ U i, T v ∈ H ⊔ U i) (φ : Dual L V) (x : H) :
    residueMap (pointJet b c p U r T hr ht) (universal b c p.p U r φ x) = φ x := by
  change (pointJet b c p U r T hr ht (universal b c p.p U r φ x)).fst = φ x
  rw [jet_entry]
  rfl

theorem residue_origin (T : End L V) (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (ht : ∀ i, ∀ v ∈ H ⊓ U i, T v ∈ H ⊔ U i) :
    residueMap (pointJet b c p U r T hr ht) = origin b c p U r hr := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  rw [← coords_basis b c]
  change residueMap _ (universal b c p.p U r (b i) (c j)) =
    origin b c p U r hr (universal b c p.p U r (b i) (c j))
  rw [origin, residue_entry, residue_entry]


/-- The universal graph columns, pointed at H. -/
def originChart (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i) :
    PlaneChart (origin b c p U r hr) H where
  entry := universal b c p.p U r
  residue := residue_entry b c p U r 0 hr (by intros; simp)
  projection := p.p
  retraction := p.fixes
  normalized := (universal_relations b c p.p U r).1
  generates := specialized_generate b c _ (Ideal.Quotient.mkₐ_surjective _ _)

theorem origin_rank (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i) (i : τ) :
    (originChart b c p U r hr).RankLE (U i) (r i) :=
  (universal_relations b c p.p U r).2 i

theorem origin_tangent (T : End L V) (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (ht : ∀ i, ∀ v ∈ H ⊓ U i, T v ∈ H ⊔ U i) (hne : action H T ≠ 0) :
    ∃ d, First (origin b c p U r hr) d ∧ d ≠ 0 := by
  refine ⟨_, ?_, jet_nonzero b c p U r T hr ht hne⟩
  rw [← residue_origin b c p U r T hr ht]
  exact tangent_first _

end ThreePlane.Affine
