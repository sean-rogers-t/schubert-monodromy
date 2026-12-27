module

public import ThreeGlobal.ProfileLink
public import ThreeGlobal.PairFramed
public import ThreeGlobal.PairLifts

/-!
# Recovering both incidence points from an integral family

A frame can leave the big cell between the two reductions. We work
locally at each end, then compare the resulting lifts over the common
fraction field. In particular the family need not be flat over the
parameter space of flags.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Trait
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

variable {K L ι S A B : Type} [Field K] [Field L] [Algebra K L] [CommRing S]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}
    {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) S]
    {s : Shape a n m} (C : Chart (schubertMap K n m a) b S)

local instance tensorConstants : Algebra K (S ⊗[Ring b] S) := pairAlgebra K b S

/-- The ordered pair determined by the central subspaces and normalized
flag coordinates, with the extra arm frames forgotten. -/
structure Realizes (z : ChainPair (heights s) k A) (φ : S ⊗[Ring b] S →ₐ[K] A) : Prop where
  arrows : ∃ Z, z.ar = arms (flagTuple φ.toRingHom) Z
  left : z.H = Grass.raw (testPlane C (firstMap φ.toRingHom))
  right : z.P = Grass.raw (testPlane C (secondMap φ.toRingHom))

theorem Realizes.unique {z : ChainPair (heights s) k A} {φ ψ : S ⊗[Ring b] S →ₐ[K] A}
    (hf : Realizes C z φ) (hg : Realizes C z ψ) : φ = ψ := by
  obtain ⟨_,hf'⟩ := hf.arrows
  obtain ⟨_,hg'⟩ := hg.arrows
  have he := (arms_injective (hf'.symm.trans hg')).1
  have hb : φ.toRingHom.comp (algebraMap (Ring b) (S ⊗[Ring b] S)) =
      ψ.toRingHom.comp (algebraMap (Ring b) (S ⊗[Ring b] S)) := by
    apply germ_ext
    rw [tuple_aeval φ,tuple_aeval ψ,he]
  apply AlgHom.toRingHom_injective
  apply pair_map_ext
  · exact chart_inj C (by rw [firstMap_base,firstMap_base]; exact hb)
      (Grass.raw_injective (hf.left.symm.trans hg.left))
  · exact chart_inj C (by rw [secondMap_base,secondMap_base]; exact hb)
      (Grass.raw_injective (hf.right.symm.trans hg.right))

theorem Realizes.map {z : ChainPair (heights s) k A} {φ : S ⊗[Ring b] S →ₐ[K] A}
    (hf : Realizes C z φ) (f : A →ₐ[K] B) :
    Realizes C (z.map f.toRingHom) (f.comp φ) := by
  constructor
  · obtain ⟨Z,hz⟩ := hf.arrows
    refine ⟨Z.map f.toRingHom, ?_⟩
    change (fun i => (z.ar i).map f.toRingHom) =
      arms (f.toRingHom ∘ flagTuple φ.toRingHom) _
    rw [hz,arms_map]
  · change extend f.toRingHom z.H =
      Grass.raw (testPlane C (f.toRingHom.comp (firstMap φ.toRingHom)))
    rw [hf.left,testPlane_map,Grass.raw_map]
    rfl
  · change extend f.toRingHom z.P =
      Grass.raw (testPlane C (f.toRingHom.comp (secondMap φ.toRingHom)))
    rw [hf.right,testPlane_map,Grass.raw_map]
    rfl

variable [Algebra (Ring b) L]
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    (π ρ : S →ₐ[Ring b] L)

def endpoint : PlaneLifts a m x (chartPlane C π) (chartPlane C ρ) (AlgHom.id K L) :=
  toPlaneLifts he C π ρ (AlgHom.id K L) ⟨pairValue he π ρ,rfl⟩

theorem realize_local (e : ExactPlane a m (cellOver L x) (chartPlane C π))
    (e' : ExactPlane a m (cellOver L x) (chartPlane C ρ))
    [IsLocalRing A] (w : A →ₐ[K] L) [IsLocalHom w] (r : ChainPair (heights s) k A)
    {Z : Bases ι n L} (h : Matches (endpoint C he π ρ) Z (r.map w.toRingHom)) :
    ∃ φ : S ⊗[Ring b] S →ₐ[K] A, Realizes C r φ ∧
      w.toRingHom.comp φ.toRingHom = (tensorPair π ρ).toRingHom := by
  obtain ⟨u,Y,hu⟩ := matches_preimage s e e' h
    (show ChainLifts (r.map w.toRingHom) w from ⟨r,rfl⟩)
  obtain ⟨z,rfl⟩ := toPlaneLifts_surjective he C π ρ w u
  exact ⟨z.val,⟨⟨Y.val,hu.arrows⟩,hu.left,hu.right⟩,z.property⟩

end ThreePlane.Profile
