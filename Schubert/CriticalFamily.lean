module

public import Schubert.CriticalLocus

@[expose] public section

/-!
# A height-one frame generalizing an arbitrary critical marked point

Take one genuine factor of the moving-frame Jacobian in the prime of
relations of the given point. The local family over the whole ambient
local ring transports the specialization to the actual marked scheme.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

variable {R E : Type u} [CommRing R] [Field E]

omit [Fintype α] [Fintype ι] in
theorem entries_map (ρ : R →+* E) (x : SrcIdx α β a → R) :
    entries (sourceMap ρ ((sEquiv (a := a)).symm x)) = fun i => ρ (x i) := by
  funext j
  rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

theorem specializes_family [IsLocalRing R] [Algebra k R] [Algebra k E]
    (ρ : R →ₐ[k] K) (φ : R →ₐ[k] E) (hu : ∀ r, ρ r ≠ 0 → IsUnit r)
    (D : Data R α β a) :
    point k (mapTotal φ.toRingHom D) ⤳ point k (mapTotal ρ.toRingHom D) := by
  unfold point
  rw [← marked_natural,← marked_natural]
  change marked k (a := a) D (Spec.map (CommRingCat.ofHom φ.toRingHom)
    (IsLocalRing.closedPoint E)) ⤳ marked k (a := a) D
    (Spec.map (CommRingCat.ofHom ρ.toRingHom) (IsLocalRing.closedPoint K))
  rw [closed_of_reflect k ρ hu]
  exact (IsLocalRing.specializes_closedPoint _).map (marked k (a := a) D).continuous

abbrev canonicalFrame (q : Ideal (MvPolynomial (SrcIdx α β a) k)) [q.IsPrime] :
    SFrame (FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)) α β a :=
  (sEquiv (a := a)).symm (Derivative.genericCoords q)

variable [DecidableEq β] [DecidableEq ι]
    (e : (ι × β) ≃ Out α β ι a)

/-- A critical marked point carrying a generic frame on a surviving component. -/
def TopFrame (x : Relative.Marked k α β a) : Prop :=
  ∃ (q : Ideal (MvPolynomial (SrcIdx α β a) k)) (_ : q.IsPrime)
    (T : Data (FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)) α β a),
    AtFrame T (canonicalFrame k q) ∧ Good k T ∧ Survives k e (canonicalFrame k q) ∧ point k T = x

variable [CharZero k]

set_option maxHeartbeats 800000 in
theorem top_specializes (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    {T : Data K α β a} {z : SFrame K α β a}
    (hz : AtFrame T z) (h : Good k T) (hs : Singular T) :
    ∃ x, TopFrame k e x ∧ x ⤳ point k T := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have dim := Nat.add_pos_left hk (Fintype.card β)
  have hb := (h.jacobian_iff dim hz e).mp hs
  obtain ⟨q,hq,ht,hbq,R,_,_,_,x,ρ,φ,hρ,hu,hφ⟩ := Elimination.equation_axes k
    (entries z) _ (Witness.jacobian_ne_zero k e hk hm cap total) hb
  let w : SFrame R α β a := (sEquiv (a := a)).symm x
  have red : sourceMap ρ.toRingHom w = z := by
    apply entries_injective
    unfold w
    rw [entries_map]
    exact funext hρ
  have gen : sourceMap φ.toRingHom w = canonicalFrame k q := by
    apply entries_injective
    unfold w canonicalFrame
    rw [entries_map,entries_unflatten]
    exact funext hφ
  obtain ⟨D,hD⟩ := graph_family hk ρ.toRingHom hu w (red.symm ▸ hz.full)
  have hr := hD K ρ.toRingHom
  rw [red] at hr
  have he := hr.unique hz dim (h.lines dim hz)
  let E := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hg := hD E φ.toRingHom
  rw [gen] at hg
  have sp := specializes_family k ρ φ hu D
  rw [he] at sp
  have good : Good k (mapTotal φ.toRingHom D) :=
    (sp.map (projection k α β a).continuous).mem_open (finiteOpen k α β a).isOpen h
  refine ⟨_,⟨q,hq,_,hg,good,?_,rfl⟩,sp⟩
  apply survives_of_geometric _ hg.full e dim pos cap total _ _ (good.finite hg)
  · unfold canonicalFrame
    rw [entries_unflatten]
    exact Derivative.genericPoint q ht
  · unfold canonicalFrame
    rw [entries_unflatten]
    rw [← Derivative.ker_genericCoords q] at hbq
    exact hbq

end Schubert.Divisorial
