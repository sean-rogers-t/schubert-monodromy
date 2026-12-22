module

public import Schubert.CycleRamified
public import Schubert.ClosedDouble
public import Schubert.IntersectionScheme

@[expose] public section

/-! # The unmarked determinantal cycle on the simple branch -/

noncomputable section
namespace Schubert.Intersection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Global Relative Divisorial

universe u

variable {K α β ι : Type u} [Field K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (B : Inputs K α β (Model.inputRanks α β a))

theorem finite_of_open (h : input K (a:=a) B (closedPoint K) ∈ finiteOpen K α β a) :
    IsFinite (toField B) := by
  let V := finiteOpen K α β a
  let f := projection K α β a
  let v := input K (a:=a) B
  have lt : Set.range v ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (closedPoint K)]
    exact h
  let q := IsOpenImmersion.lift V.ι v lt
  have eq : q ≫ V.ι = v := IsOpenImmersion.lift_fac _ _ _
  have pb : IsPullback (pullback.fst f v) (pullback.snd f v) f (q ≫ V.ι) := by
    rw [eq]; exact IsPullback.of_hasPullback _ _
  have sq := IsPullback.of_right' pb (isPullback_morphismRestrict f V).flip
  exact MorphismProperty.of_isPullback sq (finite_over_open K α β a)

def lifts : Fiber B ≃
    {x : Spec ↧K ⟶ Relative.Marked K α β a // x ≫ projection K α β a = input K (a:=a) B} := by
  refine (fiberEquiv B).trans (Equiv.ofBijective
    (fun T => ⟨marked K (a:=a) T.val,?_⟩) ⟨?_,?_⟩)
  · rw [marked_projection]
    exact congrArg (input K (a:=a)) T.property
  · exact fun _ _ eq => Subtype.ext (marked_injective K (congrArg Subtype.val eq))
  · rintro ⟨z,hz⟩
    obtain ⟨D,rfl⟩ := represented_over K z (by
      rw [Relative.toField,← Category.assoc,hz,input,prod.lift_fst])
    rw [marked_projection] at hz
    exact ⟨⟨D,input_injective K hz⟩,rfl⟩

theorem simple_degree [IsAlgClosed K] (hk : 0 < Fintype.card α)
    (h : input K (a:=a) B (closedPoint K) ∈ finiteOpen K α β a)
    (s : SimpleInput K (a:=a) B) :
    letI := finite_of_open B h
    letI := Cycles.finite_source (toField B)
    AlgebraicCycle.degree (toField B) (Cycles.fundamental (toField B)) =
      Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 := by
  let := finite_of_open B h
  have dim := Nat.add_pos_left hk (Fintype.card β)
  have ff : Finite (Fiber B) := (finite_fiber_iff B dim).mpr ⟨s.1,s.2.1⟩
  let e := (lifts B).symm.trans (finiteForget B dim ff)
  obtain ⟨_,_,T,eq,_,_,⟨_,l⟩,et⟩ := s
  rw [← Nat.card_congr e]
  refine Cycles.fiber_degree (projection K α β a) prod.fst (input K (a:=a) B)
    (inputSections K α β a B).property (marked K (a:=a) T) (by rw [marked_projection,eq]) l ?_
  intro z hz ne
  obtain ⟨D,rfl⟩ := represented_over K z (by
    rw [Relative.toField,← Category.assoc,hz,input,prod.lift_fst])
  rw [marked_projection] at hz
  exact et D (input_injective K hz) (fun hd => ne (congrArg (marked K (a:=a)) hd))

end Schubert.Intersection
