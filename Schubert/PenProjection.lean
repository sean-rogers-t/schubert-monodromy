module

public import Schubert.PenProper
public import Schubert.PenConnected

@[expose] public section

/-! # Monodromy and ramification for one and the same projection -/

noncomputable section
namespace Schubert.OneInput
open Topology Filter PenFlag PenMember FrameMap Analytic PenSolutions Intrinsic Global
open Divisorial MvPolynomial

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

abbrev restriction (P : Flag ℂ α β a i) :=
  (ordinaryBase P).restrictPreimage (projection P)

/-- Forget the two proofs of membership and retain the actual solution. -/
def sheets (P : Flag ℂ α β a i) (b : ordinaryBase P) :
    (restriction P ⁻¹' {b}) ≃ Solutions (Fintype.card α) (underlying b.val.val) :=
  (PenMotion.fiberEquiv _ _ b).trans (allSolutions P b.val)

/-- This is the action of the fundamental group of the pencil minus
its actual branch values, at an arbitrary base point. -/
def FullMonodromy (P : Flag ℂ α β a i) (d : ℕ) : Prop :=
  PathConnectedSpace ↥(ordinaryBase P) ∧
  ∃ cov : IsCoveringMap (restriction P), ∀ b : ordinaryBase P,
    Finite (restriction P ⁻¹' {b}) ∧ Nat.card (restriction P ⁻¹' {b}) = d ∧
    Function.Surjective (cov.monodromyPerm b) ∧
    Function.Surjective ((sheets P b).permCongrHom.toMonoidHom.comp (cov.monodromyPerm b))

theorem full_monodromy {P : Flag ℂ α β a i} {d : ℕ} (sym : Symmetric P d) :
    FullMonodromy P d := by
  obtain ⟨pc,cov,all⟩ := sym
  let c := unbranched_cover P cov
  refine ⟨(exchange P).pathConnectedSpace,c,?_⟩
  intro b
  let t := (exchange P).symm b
  obtain ⟨fin,cnt,sur,_⟩ := all t
  let e : (cover P ⁻¹' {t}) ≃ (restriction P ⁻¹' {exchange P t}) :=
    { toFun := fun u => ⟨(exchangeTotal P).symm u.val,
        congrArg (exchange P) (show cover P u.val = t from u.property)⟩
      invFun := fun u => ⟨exchangeTotal P u.val,
        congrArg (exchange P).symm (show restriction P u.val = exchange P t from u.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have action : Function.Surjective (c.monodromyPerm b) :=
    Analytic.full_transfer cov c (exchangeTotal P).symm (exchange P)
      (exchangeTotal P).symm.continuous (exchange P).continuous (fun _ => rfl)
      t e (fun _ => rfl) sur
  have : Finite (Solutions (Fintype.card α) (underlying b.val.val)) := fin
  exact ⟨Finite.of_equiv _ (sheets P b).symm,(Nat.card_congr (sheets P b)).trans cnt,
    action,(sheets P b).permCongrHom.surjective.comp action⟩

theorem exact_branch (P : Flag ℂ α β a i)
    (covering : IsCoveringMapOn (projection P) (ordinaryBase P))
    (simple : ∀ b ∈ branchValues P, OneDouble (projection P) b) (b : Base P) :
    b ∈ branchValues P ↔ ∃ z, projection P z = b ∧ ¬ IsLocalHomeomorphOn (projection P) {z} := by
  refine ⟨fun h => (simple b h).unique.exists,?_⟩
  rintro ⟨z,hz,ram⟩ hb
  apply ram
  intro y hy
  have he : y = z := hy
  rw [he]
  exact covering.isLocalHomeomorphOn _ (show projection P z ∈ ordinaryBase P by rw [hz]; exact hb)

variable [Fintype ι]
open scoped Classical

/-- Detailed conclusion for one flag. The local analytic certificate
retains the affine frames witnessing the power series, while the
monodromy and all local topological properties are expressed entirely
on the unmarked incidence in Grassmannians. -/
structure PencilTheorem (P : Flag ℂ α β a i) (d : ℕ) : Prop where
  line : Nonempty (OnePoint ℂ ≃ₜ Base P)
  compact : CompactSpace (Total P)
  pathConnected : PathConnectedSpace (Total P)
  proper : IsProperMap (projection P)
  covering : IsCoveringMapOn (projection P) (ordinaryBase P)
  monodromy : FullMonodromy P d
  finite : (branchValues P).Finite
  nonempty_iff : (branchValues P).Nonempty ↔ 1 < d
  branch_iff : ∀ b : Base P, b ∈ branchValues P ↔
    ∃ z, projection P z = b ∧ ¬ IsLocalHomeomorphOn (projection P) {z}
  simple : ∀ b ∈ branchValues P, SimpleBranchAt P d b
  degree : ∀ b : Base P, Special.DegreeAt (a:=a) b.val d
  analytic : ∃ (x v : TgtIdx α β a → ℂ) (h : Adapted i x v),
    flagOf i x v h = P ∧ BranchControl i x v h d

end Schubert.OneInput
