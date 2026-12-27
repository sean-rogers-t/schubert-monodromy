module

public import ThreeGlobal.PairLiftsData

/-!
# Ring maps from the ordered-pair algebra

The structural ring map to the test algebra varies with the flag
coordinates. Two ring maps agreeing on that base give precisely one
map from the tensor square. Pointed maps also factor uniquely through
localization at the assigned point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open scoped TensorProduct

section Tensor

variable {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [CommRing B]

def firstMap (φ : S ⊗[R] S →+* A) : S →+* A :=
  φ.comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom

def secondMap (φ : S ⊗[R] S →+* A) : S →+* A :=
  φ.comp (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toRingHom

theorem firstMap_base (φ : S ⊗[R] S →+* A) :
    (firstMap φ).comp (algebraMap R S) = φ.comp (algebraMap R (S ⊗[R] S)) := by
  apply RingHom.ext
  intro r
  change φ (algebraMap R S r ⊗ₜ[R] (1 : S)) = φ (algebraMap R (S ⊗[R] S) r)
  rw [Algebra.TensorProduct.algebraMap_apply]

theorem secondMap_base (φ : S ⊗[R] S →+* A) :
    (secondMap φ).comp (algebraMap R S) = φ.comp (algebraMap R (S ⊗[R] S)) := by
  apply RingHom.ext
  intro r
  change φ ((1 : S) ⊗ₜ[R] algebraMap R S r) = φ (algebraMap R (S ⊗[R] S) r)
  rw [Algebra.TensorProduct.algebraMap_apply']

theorem firstMap_pair [Algebra R A] (π ρ : S →ₐ[R] A) :
    firstMap (tensorPair π ρ).toRingHom = π.toRingHom := by
  apply RingHom.ext
  intro s
  change tensorPair π ρ (s ⊗ₜ[R] (1 : S)) = π s
  rw [tensorPair_tmul, map_one, mul_one]

theorem secondMap_pair [Algebra R A] (π ρ : S →ₐ[R] A) :
    secondMap (tensorPair π ρ).toRingHom = ρ.toRingHom := by
  apply RingHom.ext
  intro s
  change tensorPair π ρ ((1 : S) ⊗ₜ[R] s) = ρ s
  rw [tensorPair_tmul, map_one, one_mul]

theorem pair_map_ext {φ ψ : S ⊗[R] S →+* A}
    (h₁ : firstMap φ = firstMap ψ) (h₂ : secondMap φ = secondMap ψ) : φ = ψ := by
  apply RingHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    have he : x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : S)) * ((1 : S) ⊗ₜ[R] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [he, map_mul, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ y)

theorem pair_map_exists (u : R →+* A) (α β : S →+* A)
    (hα : α.comp (algebraMap R S) = u) (hβ : β.comp (algebraMap R S) = u) :
    ∃ φ : S ⊗[R] S →+* A, firstMap φ = α ∧ secondMap φ = β ∧
      φ.comp (algebraMap R (S ⊗[R] S)) = u := by
  let : Algebra R A := u.toAlgebra
  let v : S →ₐ[R] A := { toRingHom := α, commutes' := DFunLike.congr_fun hα }
  let z : S →ₐ[R] A := { toRingHom := β, commutes' := DFunLike.congr_fun hβ }
  exact ⟨_, firstMap_pair v z, secondMap_pair v z, (tensorPair v z).comp_algebraMap⟩

theorem firstMap_comp (φ : S ⊗[R] S →+* A) (f : A →+* B) :
    firstMap (f.comp φ) = f.comp (firstMap φ) := rfl

theorem secondMap_comp (φ : S ⊗[R] S →+* A) (f : A →+* B) :
    secondMap (f.comp φ) = f.comp (secondMap φ) := rfl

end Tensor

section Local

variable {K L A B T : Type} [Field K] [Field L] [Algebra K L]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [CommRing T]

/-- The localization at the kernel of a field-valued point. -/
abbrev AtValue (q : T →+* L) :=
  @Localization.AtPrime T _ (RingHom.ker q) (RingHom.ker_isPrime q)

/-- The canonical field-valued point of the local ring. -/
def localValue (q : T →+* L) : AtValue q →+* L := by
  haveI : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  exact IsLocalization.lift (M := (RingHom.ker q).primeCompl)
    (g := q) fun s => isUnit_iff_ne_zero.mpr s.property

theorem localValue_comp (q : T →+* L) :
    (localValue q).comp (algebraMap T (AtValue q)) = q := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  exact IsLocalization.lift_comp (M := (RingHom.ker q).primeCompl)
    (g := q) fun s => isUnit_iff_ne_zero.mpr s.property

instance localValue_local (q : T →+* L) : IsLocalHom (localValue q) := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  constructor
  intro z hz
  obtain ⟨⟨s, t⟩, he⟩ := IsLocalization.surj (RingHom.ker q).primeCompl z
  have hs : IsUnit (localValue q (algebraMap T (AtValue q) s)) := by
    rw [← he, map_mul]
    exact hz.mul ((IsLocalization.map_units (AtValue q) t).map (localValue q))
  change IsUnit (((localValue q).comp (algebraMap T (AtValue q))) s) at hs
  rw [localValue_comp] at hs
  exact isUnit_of_dvd_unit ⟨_, he.symm⟩
    ((IsLocalization.AtPrime.isUnit_to_map_iff (AtValue q) (RingHom.ker q) s).mpr (isUnit_iff_ne_zero.mp hs))

/-- The center on the localized ring as a map of algebras. -/
def localAugment [Algebra K T] (q : T →ₐ[K] L) : AtValue q.toRingHom →ₐ[K] L where
  toRingHom := localValue q.toRingHom
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply K T]
    exact (DFunLike.congr_fun (localValue_comp q.toRingHom) _).trans (q.commutes r)

instance localAugment_local [Algebra K T] (q : T →ₐ[K] L) :
    IsLocalHom (localAugment q) :=
  ⟨fun a => IsLocalHom.map_nonunit (f := localValue q.toRingHom) a⟩

variable [Algebra K T] {q : T →+* L} {w : A →ₐ[K] L} {w' : B →ₐ[K] L}

section Extension

variable {E : Type} [Field E] [Algebra K E] {v : L →+* E}
  {q' : T →+* E} (h : v.comp q = q') {u : A →ₐ[K] E}

/-- A field extension leaves the source localization unchanged. -/
def restrictLiftOver (z : Pointed (v.comp (localValue q)) u) : Pointed q' u :=
  ⟨z.val.comp (IsScalarTower.toAlgHom K T (AtValue q)), by
    change (u.toRingHom.comp z.val.toRingHom).comp (algebraMap T (AtValue q)) = q'
    rw [z.property, RingHom.comp_assoc, localValue_comp, h]⟩

omit [Algebra K L] in
theorem restrictLiftOver_bijective (u : A →ₐ[K] E) [IsLocalHom u] :
    Function.Bijective (restrictLiftOver h (u := u)) := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  constructor
  · intro z z' hz
    apply Subtype.ext
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (RingHom.ker q).primeCompl
    exact congrArg (fun x : Pointed q' u => x.val.toRingHom) hz
  intro z
  have hu (s : (RingHom.ker q).primeCompl) : IsUnit (z.val s.val) := by
    apply (isUnit_map_iff u _).mp
    change IsUnit ((u.toRingHom.comp z.val.toRingHom) s.val)
    rw [z.property, ← h, RingHom.comp_apply]
    exact (isUnit_iff_ne_zero.mpr (show q s.val ≠ 0 from s.property)).map v
  let ψ : AtValue q →ₐ[K] A := IsLocalization.liftAlgHom hu
  have hψ : ψ.toRingHom.comp (algebraMap T (AtValue q)) = z.val.toRingHom :=
    IsLocalization.lift_comp (g := z.val.toRingHom) hu
  have hv : u.toRingHom.comp ψ.toRingHom = v.comp (localValue q) := by
    apply IsLocalization.ringHom_ext (RingHom.ker q).primeCompl
    rw [RingHom.comp_assoc, hψ, z.property, RingHom.comp_assoc, localValue_comp, h]
  exact ⟨⟨ψ,hv⟩, Subtype.ext (AlgHom.toRingHom_injective hψ)⟩

/-- The affine points over the extended field represent lifts from the
original local ring with extended values. -/
def localEquivOver (u : A →ₐ[K] E) [IsLocalHom u] :
    Pointed (v.comp (localValue q)) u ≃ Pointed q' u :=
  Equiv.ofBijective (restrictLiftOver h) (restrictLiftOver_bijective h u)

omit [Algebra K L] in
theorem localEquivOver_natural {u' : B →ₐ[K] E} [IsLocalHom u] [IsLocalHom u']
    (z : Pointed (v.comp (localValue q)) u) (f : A →ₐ[K] B) (hf : u'.comp f = u) :
    localEquivOver h u' (z.map f hf) = (localEquivOver h u z).map f hf := rfl

end Extension

/-- Restrict an algebra map to the original pointed affine ring. -/
def restrictLift (z : Pointed (localValue q) w) : Pointed q w :=
  restrictLiftOver (v := RingHom.id L) (q := q) (q' := q) rfl z

theorem restrictLift_bijective (q : T →+* L) (w : A →ₐ[K] L) [IsLocalHom w] :
    Function.Bijective (restrictLift (q := q) (w := w)) :=
  restrictLiftOver_bijective (v := RingHom.id L) (q := q) (q' := q) rfl w

/-- The original affine ring and its localization have the same
lifts against any unit-reflecting test map into a field. -/
def localEquiv (q : T →+* L) (w : A →ₐ[K] L) [IsLocalHom w] :
    Pointed (localValue q) w ≃ Pointed q w :=
  Equiv.ofBijective restrictLift (restrictLift_bijective q w)

theorem localEquiv_natural [IsLocalHom w] [IsLocalHom w'] (z : Pointed (localValue q) w)
    (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    localEquiv q w' (z.map f hf) = (localEquiv q w z).map f hf := rfl

end Local

end ThreePlane.Pair
