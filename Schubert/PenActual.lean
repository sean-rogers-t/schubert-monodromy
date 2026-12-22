module

public import Schubert.PenMemberBasic
public import Schubert.PenVertical
public import Schubert.PenRestrict

@[expose] public section

/-! # Symmetric monodromy on the restricted incidence itself

The base only remembers the flag, the fixed planes and the intermediate
plane. Its total space only remembers an input and an unmarked solution.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember FrameMap Analytic Global PenMotion PenPresent PenTopo MvPolynomial

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}
    {i : ι}

/-- Restriction of the unmarked incidence to the actual transverse members. -/
abbrev cover (P : Flag ℂ α β a i) :=
  (domain P).restrictPreimage (project α β a)

def identify (P : Flag ℂ α β a i) (b : domain P) :
    (cover P ⁻¹' {b}) ≃ Solutions (Fintype.card α) (underlying b.val.val) :=
  (fiberEquiv _ _ b).trans (solutions b.val)

/-- The full permutation action on the genuine solution subspaces, at
every base point in the transverse pencil. -/
def Symmetric (P : Flag ℂ α β a i) (d : ℕ) : Prop :=
  PathConnectedSpace ↥(domain P) ∧
  ∃ cov : IsCoveringMap (cover P), ∀ b : domain P,
    Finite (Solutions (Fintype.card α) (underlying b.val.val)) ∧
    Nat.card (Solutions (Fintype.card α) (underlying b.val.val)) = d ∧
    Function.Surjective (cov.monodromyPerm b) ∧
    Function.Surjective ((identify P b).permCongrHom.toMonoidHom.comp (cov.monodromyPerm b))

variable [Fintype ι] (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (pos : ∀ i, 0 < a i)
    (i : ι) [DecidablePred (slots α β a i)]
    (x v : TgtIdx α β a → ℂ) (h : Adapted i x v)

include hk hm cap total pos in
theorem symmetric_of_family {p : MvPolynomial (TgtIdx α β a) ℚ}
    {R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ}
    (np : p ≠ 0) (ok : Valid p) (nr : R ≠ 0) (lab : LocalLabels (PenFamily.G (slots α β a i) p R))
    (zero : ∀ b : PenFamily.S R, PenFamily.G (slots α β a i) p R b 0)
    (mem : aeval (Sum.elim x v) R ≠ 0)
    (pc : PathConnectedSpace ↥(domain (flagOf i x v h))) :
    Symmetric (flagOf i x v h) (Divisorial.sheetCount ℂ α β a hk) := by
  let P := flagOf i x v h
  let b : PenFamily.S R := ⟨Sum.elim x v,mem⟩
  let w : Total (PenFamily.G (slots α β a i) p R) := ⟨(b,0),zero b⟩
  let c := transverseCover hk hm cap total
  let f := PenMotion.line (PenPresent.actual (slots α β a i) R ok) w
  have hf : ∀ t, f t ∈ domain P := fun t => member_belongs i x v h (some t.val)
  have sur := restrict_full c (domain P) f hf (vertical w)
    (on_each_line hk hm cap total pos i np ok nr lab w)
  refine ⟨pc,c.restrictPreimage (domain P),fun u => ?_⟩
  obtain ⟨δ⟩ := pc.joined ⟨f (vertical w),hf _⟩ u
  have all := full_along_path (c.restrictPreimage (domain P)) δ sur
  exact ⟨(number hk hm cap total u.val).1,(number hk hm cap total u.val).2,all,
    (identify P u).permCongrHom.surjective.comp all⟩

end Schubert.OneInput
