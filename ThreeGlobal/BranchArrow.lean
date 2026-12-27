module

public import ThreeGlobal.BranchArrowCoordinates
public import ThreeGlobal.ExchangeMinimum
import Mathlib.Algebra.CharZero.Infinite

/-!
# Generation by affine arrow inertia

At any balanced packet problem on independent arrows, all geometric
permutations are products of inertia permutations at divisors of the
full affine space of arrows. This holds over an arbitrary algebraically
closed overfield.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {ar : ι → Arrows n L} {r : VectorZ ι n}

def restrictToArrows (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L) :
    (L ≃ₐ[Branch.coordField K (entries ar)] L) →* fixing K ar :=
  (AlgEquiv.restrictScalarsHom K).codRestrict (fixing K ar)
    fun σ t => σ.commutes (Cover.fieldEntries K (entries ar) t)

theorem restrictToArrows_surjective (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L) :
    Function.Surjective (restrictToArrows K ar) := by
  intro g
  let F := Branch.coordField K (entries ar)
  have eq : g.val.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨t, rfl⟩
    exact g.property t
  exact ⟨AlgEquiv.ofCommutes g.val.toRingEquiv (fun c => DFunLike.congr_fun eq c), rfl⟩

/-- Inertia over the full affine arrow space, represented in the
same group fixing all entries that acts on the packets. -/
def arrowInertia (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L) :
    Set (fixing K ar) :=
  restrictToArrows K ar '' Branch.inertia K (entries ar)

variable [Fintype ι] [CharZero K]

/-- A finite collection of algebraic coordinates detects the image of one packet. -/
theorem Problem.coordinate_set (q : Problem K ar r) (X : Fiber ar r) :
    ∃ s : Set L, s.Finite ∧
      (∀ z ∈ s, IsAlgebraic (Algebra.adjoin K (Set.range (entries ar))) z) ∧
      ∀ f g : fixing K ar, (∀ z ∈ s, f.val z = g.val z) →
        action K ar r f X = action K ar r g X := by
  obtain ⟨a, U, _, hU, _⟩ := PacketChart.common K X.property.2 X.property.2
  have hp : preserved ar (a.packet U) := hU.symm ▸ X.property.1
  have hn := (rk_nonneg X.val).trans_eq X.property.2
  let u := a.parameters U ar
  refine ⟨Set.range u, Set.finite_range _, ?_, fun f g e => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (a.generic_parameters q.free hn q.zero hp).2 t
  have eq : f.val ∘ u = g.val ∘ u := funext fun t => e _ ⟨t, rfl⟩
  apply Subtype.ext
  rw [action_val, action_val, ← hU]
  funext v
  change conjugatePlane f.val (a.packet (a.graphs u) v) =
    conjugatePlane g.val (a.packet (a.graphs u) v)
  rw [a.packet_map, a.packet_map, eq]

variable [IsAlgClosed K] [IsAlgClosed L]

/-- Products of affine arrow inertia agree simultaneously on the full
fiber with any desired automorphism fixing the arrow entries. -/
theorem Problem.interpolate_inertia (q : Problem K ar r) (f : fixing K ar) :
    ∃ g ∈ Subgroup.closure (arrowInertia K ar), action K ar r g = action K ar r f := by
  have := q.finite
  choose s hs ha he using q.coordinate_set
  obtain ⟨τ, rfl⟩ := restrictToArrows_surjective K ar f
  obtain ⟨σ, hσ, e⟩ := Branch.interpolate q.free (⋃ X, s X) (Set.finite_iUnion hs)
    (by
      intro z hz
      obtain ⟨X, hX⟩ := Set.mem_iUnion.mp hz
      exact ha X z hX) τ
  refine ⟨restrictToArrows K ar σ, ?_, Equiv.Perm.ext fun X => he X _ _ ?_⟩
  · rw [arrowInertia, ← MonoidHom.map_closure]
    exact ⟨σ, hσ, rfl⟩
  exact fun z hz => e z (Set.mem_iUnion.mpr ⟨X, hz⟩)

/-- The inertia permutations generate precisely the given permutation group. -/
theorem Problem.arrow_generation (q : Problem K ar r) :
    Subgroup.closure (action K ar r '' arrowInertia K ar) = (action K ar r).range := by
  rw [← MonoidHom.map_closure]
  refine le_antisymm (fun _ ⟨g, _, e⟩ => ⟨g, e⟩) ?_
  rintro _ ⟨g, rfl⟩
  exact q.interpolate_inertia g

/-- Any packet can be reached by a product of affine arrow inertia elements. -/
theorem Problem.inertia_orbit (q : Problem K ar r) (X Y : Fiber ar r) :
    ∃ g ∈ Subgroup.closure (arrowInertia K ar), action K ar r g X = Y := by
  obtain ⟨f, hf⟩ := q.orbit X Y
  obtain ⟨g, hg, e⟩ := q.interpolate_inertia f
  exact ⟨g, hg, (DFunLike.congr_fun e X).trans hf⟩

/-- Already a single affine divisorial inertia element must move
any specified packet in a nontrivial fiber. -/
theorem Problem.exists_inertia (q : Problem K ar r) [Nontrivial (Fiber ar r)]
    (X : Fiber ar r) :
    ∃ g ∈ arrowInertia K ar, action K ar r g X ≠ X := by
  by_contra! h
  obtain ⟨Y, hY⟩ := exists_ne X
  obtain ⟨g, hg, e⟩ := q.inertia_orbit X Y
  have le : Subgroup.closure (arrowInertia K ar) ≤
      (MulAction.stabilizer (Equiv.Perm (Fiber ar r)) X).comap (action K ar r) :=
    (Subgroup.closure_le _).mpr fun f hf => h f hf
  exact hY (e.symm.trans (le hg))

end ThreePlane.Exchange
