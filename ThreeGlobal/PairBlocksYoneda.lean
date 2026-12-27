module

public import ThreeGlobal.PairLiftsTensor

/-!
# Comparing the local rings at two field-valued points

The localizations themselves are admissible pointed test algebras.
A natural equivalence on all such tests gives mutually inverse
algebra homomorphisms on these localizations.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

variable {K L A B T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {w : A →ₐ[K] L} {w' : B →ₐ[K] L}
section Local

variable [CommRing T] [CommRing D]

theorem localValue_isLocalHom (q : T →+* L) : IsLocalHom (localValue q) := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  constructor
  intro x hx
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker q).primeCompl x
  have h := hx.mul ((IsLocalization.map_units (AtValue q) b).map (localValue q))
  rw [← map_mul, IsLocalization.mk'_spec] at h
  have ha : IsUnit (q a) := by
    rw [← localValue_comp q]
    exact h
  exact isUnit_of_mul_isUnit_left
    (y := algebraMap T (AtValue q) b.val) (by
      rw [IsLocalization.mk'_spec, IsLocalization.AtPrime.isUnit_to_map_iff (AtValue q) (RingHom.ker q)]
      exact ha.ne_zero)

variable [Algebra K T] [Algebra K D]

def testValue (q : T →+* L) (hq : ∀ c, q (algebraMap K T c) = algebraMap K L c) :
    AtValue q →ₐ[K] L :=
  { localValue q with
    commutes' := fun c => by
      rw [IsScalarTower.algebraMap_apply K T (AtValue q)]
      exact (DFunLike.congr_fun (localValue_comp q) (algebraMap K T c)).trans (hq c) }

instance testValue_isLocalHom (q : T →+* L)
    (hq : ∀ c, q (algebraMap K T c) = algebraMap K L c) :
    IsLocalHom (testValue q hq) :=
  ⟨fun x h => (localValue_isLocalHom q).map_nonunit x h⟩

/-- An equivalence of pointed tests, natural for maps over the given field,
identifies the local rings as algebras over the constants. -/
def pointedStalkEquiv (q : T →+* L) (q' : D →+* L)
    (hq : ∀ c, q (algebraMap K T c) = algebraMap K L c)
    (hq' : ∀ c, q' (algebraMap K D c) = algebraMap K L c)
    (E : ∀ {A : Type} [CommRing A] [Algebra K A] [IsLocalRing A]
      (w : A →ₐ[K] L) [IsLocalHom w], Pointed q w ≃ Pointed q' w)
    (he : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
      [IsLocalRing A] [IsLocalRing B] {w : A →ₐ[K] L} {w' : B →ₐ[K] L}
      [IsLocalHom w] [IsLocalHom w'] (z : Pointed q w) (f : A →ₐ[K] B) (hf : w'.comp f = w),
      E w' (z.map f hf) = (E w z).map f hf) : AtValue q ≃ₐ[K] AtValue q' := by
  let e {A : Type} [CommRing A] [Algebra K A] [IsLocalRing A] (w : A →ₐ[K] L)
      [IsLocalHom w] : Pointed (localValue q) w ≃ Pointed (localValue q') w :=
    ((localEquiv q w).trans (E w)).trans (localEquiv q' w).symm
  have nat {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
      [IsLocalRing A] [IsLocalRing B] {w : A →ₐ[K] L} {w' : B →ₐ[K] L}
      [IsLocalHom w] [IsLocalHom w'] (z : Pointed (localValue q) w)
      (f : A →ₐ[K] B) (hf : w'.comp f = w) :
      e w' (z.map f hf) = (e w z).map f hf := by
    apply (localEquiv q' w').injective
    rw [localEquiv_natural]
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, localEquiv_natural, he]
  let x := testValue q hq
  let y := testValue q' hq'
  let u : Pointed (localValue q) x := ⟨AlgHom.id _ _, rfl⟩
  let v : Pointed (localValue q') y := ⟨AlgHom.id _ _, rfl⟩
  let g := e x u
  let f := (e y).symm v
  have hf : y.comp f.val = x := AlgHom.toRingHom_injective f.property
  have hg : x.comp g.val = y := AlgHom.toRingHom_injective g.property
  refine AlgEquiv.ofAlgHom f.val g.val ?_ ?_
  · have h := nat u f.val hf
    have hx : u.map f.val hf = f := rfl
    rw [hx, show e y f = v from (e y).apply_symm_apply _] at h
    exact congrArg Subtype.val h.symm
  · have h := nat f g.val hg
    rw [show e y f = v from (e y).apply_symm_apply _] at h
    have hx : f.map g.val hg = u := (e x).injective h
    exact congrArg Subtype.val hx

end Local

end ThreePlane.Pair
