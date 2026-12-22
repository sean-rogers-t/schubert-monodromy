module

public import Schubert.Unframed
public import Schubert.AllLines

@[expose] public section

/-! # Descent to Grassmannian incidence on based local test algebras

The source and target local rings of the centered slice represent the
unmarked determinantal incidence and the input Grassmannian charts at
the chosen points. The projection is precomposition with the very same
local homomorphism whose order two is proved in LocalDescent.
-/

noncomputable section
namespace Schubert.Descent
open Jet FrameMap GrassIncidence MvPolynomial

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype α] [Fintype β]
  [Fintype ι] {γ : ι → Type*} {a : ι → ℕ} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ) (z : SFrame K α β a)
  [DecidableEq (TgtIdx α β a)] (ρ : R →ₐ[K] K)

variable (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))
  (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)

/-- The target ring represents based Grassmannian inputs. -/
def targetPoints (n : Normalized s (forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) :
    TestPoint (targetI_le s z) ρ ≃ InputChart s z ρ :=
  (Equiv.ofBijective _ (readTarget_bijective s z ρ n hρ)).trans
    (Equiv.ofBijective _ (unframe_bijective s z ρ))

/-- The source ring represents based unmarked determinantal incidence. -/
def sourcePoints (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) :
    TestPoint (sourceI_le s z) ρ ≃ IncidenceChart s z ρ :=
  (Equiv.ofBijective _ (readSource_bijective s z ρ n hρ)).trans
    (Equiv.ofBijective _ (unmark_bijective s z ρ op hρ))

/-- Evaluate the input test point attached to a normalized output. -/
theorem readTarget_eval (n : Normalized s (forget z))
    (q : TestPoint (targetI_le s z) ρ) (b : Tgt K α β a) :
    q.val (localMap _ _ (targetI_le s z) b) =
      aeval (tEquiv (a:=a) (readTarget s z ρ n q).val) b := by
  rw [read_poly]
  change _ = aeval (tEquiv (a:=a) ((tEquiv (a:=a)).symm (Jet.read _ _ q))) b
  rw [LinearEquiv.apply_symm_apply]

theorem readSource_eval (n : Normalized s (forget z))
    (p : TestPoint (sourceI_le s z) ρ) (f : Src K α β a) :
    p.val (localMap _ _ (sourceI_le s z) f) =
      aeval (sEquiv (a:=a) (readSource s z ρ n p).val) f := by
  rw [read_poly]
  change _ = aeval (sEquiv (a:=a) ((sEquiv (a:=a)).symm (Jet.read _ _ p))) f
  rw [LinearEquiv.apply_symm_apply]

include n op hρ

/-- The Grassmannian projection is induced by pullback on the local
rings. This is equality on the entire localization, including fractions. -/
theorem projection_pullback (p : TestPoint (sourceI_le s z) ρ) :
    ((targetPoints s z ρ n hρ).symm
      (projection s z ρ (sourcePoints s z ρ n op hρ p))).val =
      p.val.comp (pullback s z) := by
  let q := (targetPoints s z ρ n hρ).symm
    (projection s z ρ (sourcePoints s z ρ n op hρ p))
  have he : readTarget s z ρ n q = output s z ρ (readSource s z ρ n p) := by
    apply (unframe_bijective s z ρ).injective
    exact (targetPoints s z ρ n hρ).apply_symm_apply _
  apply local_ext _ _ (targetI_le s z)
  intro b
  change q.val _ = _
  rw [readTarget_eval s z ρ n,he,RingHom.comp_apply,pullback_apply,readSource_eval s z ρ n,
    eval_pullback_ring]
  rfl

/-- Conversely every unmarked incidence lift realizes that homomorphism. -/
theorem projection_at (v : IncidenceChart s z ρ) :
    ((targetPoints s z ρ n hρ).symm (projection s z ρ v)).val =
      ((sourcePoints s z ρ n op hρ).symm v).val.comp (pullback s z) := by
  have h := projection_pullback s z ρ n op hρ ((sourcePoints s z ρ n op hρ).symm v)
  rw [Equiv.apply_symm_apply] at h
  exact h

end Schubert.Descent
