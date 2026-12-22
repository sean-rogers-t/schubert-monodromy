module

public import Schubert.AnalyticProblem
public import Schubert.InputFrames
public import Schubert.PairSymmetry

@[expose] public section

/-!
# Presentations of transverse inputs and their solution planes

All full-rank frames for a transverse input are allowed. Independent
frames suffice to identify the fiber over one such input. The resulting
map of fibers is the graph map, not an arbitrary bijection.
-/

noncomputable section
namespace Schubert.Analytic
open Global Module FrameMap FrameInputs Intrinsic Pair

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

abbrev Good (α β : Type) [Fintype α] [Fintype β] {ι : Type} (a : ι → ℕ) :=
  {y : Target ℂ α β (fun i => Fintype.card β - a i) //
    ∃ h : ∀ i, Function.Injective (frame y i), Transverse (a:=a) (inputPoints y h)}

def present (y : Good α β a) : Locus α β a :=
  ⟨inputPoints y.val y.property.choose,y.property.choose_spec⟩

theorem present_surjective (hk : 0 < Fintype.card α) :
    Function.Surjective (present (α:=α) (β:=β) (a:=a)) := by
  intro B
  obtain ⟨y,h,e⟩ := Reindex.exists_inputFrames hk B.val
  have t : Transverse (a:=a) (inputPoints y h) := by rw [e]; exact B.property
  exact ⟨⟨y,h,t⟩,Subtype.ext e⟩

variable [Fintype ι]

def goodOfBase (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Base ℂ α β a) : Good α β a :=
  ⟨y.val,generic_frame_injective hk y.val y.property,
    fun H => (generic_regular hk hm cap total y.val y.property H).symm⟩

def toLocus (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Base ℂ α β a) : Locus α β a :=
  present (goodOfBase hk hm cap total y)

def frameFiber (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Base ℂ α β a) :
    Fiber y ≃ {x : Incidence α β a // project α β a x = toLocus hk hm cap total y} :=
  (actual hk hm cap total y).trans (solutions (toLocus hk hm cap total y)).symm

def toIncidence (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (z : Source ℂ α β a) : Incidence α β a :=
  (frameFiber hk hm cap total (projection ℂ α β a z) ⟨z,rfl⟩).val

theorem frameFiber_eq (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    {y : Base ℂ α β a} (x : Fiber y) :
    (frameFiber hk hm cap total y x).val = toIncidence hk hm cap total x.val := by
  apply Subtype.ext
  exact Prod.ext (congrArg (toLocus hk hm cap total) x.property.symm) rfl

end Schubert.Analytic
