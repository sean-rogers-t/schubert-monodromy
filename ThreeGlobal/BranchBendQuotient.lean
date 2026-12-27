module

public import ThreeGlobal.BranchBendFlat
public import ThreeGlobal.BranchExposed
public import ThreeGlobal.BranchRankTangent

/-!
# Transport of inertia signs to the canonical component problem
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open Wreath Branch
variable [Fintype ι] [CharZero K] [IsAlgClosed L]
    {f : Fiber ar r → Fiber ar t}

theorem Reduction.offset (u : Reduction K ar r b t f) (e : Edge b X Y) :
    rk (X.val ⊔ (f X).val) - rk (X.val ⊓ (f X).val) +
      shift (f X).val (f Y).val = b := by
  rw [exchange_distance u.source.free (X.balanced u.source.zero) (Y.balanced u.source.zero)
    (u.at_edge e) (u.at_edge e.symm) (u.uniform X Y)
    ((f X).property.2.trans (f Y).property.2.symm),core,show shift X.val Y.val = b from e]
  abel

theorem Reduction.face_offset (u : Reduction K ar r b t f) (e : Edge b X Y)
    (w : Way) (h : Edge d (f X) (f Y)) :
    rk (X.val ⊔ (w.cut h).val) - rk (X.val ⊓ (w.cut h).val) = b := by
  obtain ⟨l,k⟩ := exchange_face_ranks u.source.free (X.balanced u.source.zero)
    (Y.balanced u.source.zero) (u.at_edge e) (u.at_edge e.symm)
  have o := u.offset e
  rw [rk_sup,show shift (f X).val (f Y).val = d from h,(f X).property.2] at o
  rw [rk_sup,(w.cut h).property.2]
  rw [show shift (f X).val (f Y).val = d from h] at l
  cases w with
  | lower =>
    change rk X.val + (t-d) - rk (X.val ⊓ ((f X).val ⊓ (f Y).val)) -
      rk (X.val ⊓ ((f X).val ⊓ (f Y).val)) = b
    rw [l,← o]
    abel
  | upper =>
    change rk X.val + (t+d) - rk (X.val ⊓ ((f X).val ⊔ (f Y).val)) -
      rk (X.val ⊓ ((f X).val ⊔ (f Y).val)) = b
    rw [k,← o]
    abel

variable [IsAlgClosed K]

theorem CliqueMap.generators (c : CliqueMap K ar r b t f)
    (q : Problem K ar r) (m : Minimum ar r b)
    (size : ∀ X, rk (X.val ⊔ (f X).val) - rk (X.val ⊓ (f X).val) = b) :
    GeneratorData (action K ar r) (action K ar t) f dist₀ dist₀ (arrowInertia K ar) := by
  apply q.generatorData c.target (q.mixed_flat c.target) f c.equivariant
  intro g _ A moved h
  let C := action K ar r g A
  have nc : A ≠ C := fun e => moved ((c.equivariant g A).symm.trans (congrArg f e.symm))
  have lt := m.least _ _ nc
  have up := shift_triangle A.val (f A).val C.val none
  have e := congrFun (size A) none
  specialize h none
  change rk (C.val ⊔ (f A).val) none ≤ _ at h
  rw [rk_sup,C.property.2,rk_sup,A.property.2] at h
  rw [rk_sup,A.property.2] at e
  rw [inf_comm C.val] at h
  have hi : shift A.val C.val none ≤ b none := by
    simp only [shift,A.property.2,Pi.add_apply,Pi.sub_apply] at up h e ⊢
    omega
  exact moved ((c.equivariant g A).symm.trans
    ((c.cliques A C).mpr (.inr (m.center q (le_antisymm hi lt)))).symm)

/-- The actual clique quotient can be chosen with the four pairings
and compatible signs for every inertia element. -/
theorem Problem.complete_generators (q : Problem K ar r)
    (m : Minimum ar r b) (complete : ¬ Missing b Z) :
    ∃ t, ∃ f : Fiber ar r → Fiber ar t, CliqueMap K ar r b t f ∧
      (∀ X, CliqueEuler r t (rk (X.val ⊓ (f X).val))) ∧
      (∀ X, rk (X.val ⊔ (f X).val) - rk (X.val ⊓ (f X).val) = b) ∧
      GeneratorData (action K ar r) (action K ar t) f dist₀ dist₀ (arrowInertia K ar) := by
  suffices h : ∃ t, ∃ f : Fiber ar r → Fiber ar t, CliqueMap K ar r b t f ∧
      (∀ X, CliqueEuler r t (rk (X.val ⊓ (f X).val))) ∧
      (∀ X, rk (X.val ⊔ (f X).val) - rk (X.val ⊓ (f X).val) = b) by
    obtain ⟨t,f,c,he,size⟩ := h
    exact ⟨t,f,c,he,size,c.generators q m size⟩
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  rcases u.dichotomy m with h|⟨d,i⟩
  · refine ⟨t,f,⟨u.target,u.equivariant,u.onto,h⟩,?_,?_⟩
    · intro X
      obtain ⟨Y,e⟩ := m.neighbor q X
      exact (u.tables e).1
    intro X
    obtain ⟨Y,e⟩ := m.neighbor q X
    have v := u.offset e
    rwa [← (h X Y).mpr (.inr e),shift_self,add_zero] at v
  have rect := (u.target.orbital d).rectangular u.target i.iso
  obtain ⟨w,k⟩ := unique_at_clique u.target i.nearest i.iso rect (i.complete complete)
  obtain ⟨g,v,cut⟩ := clique_with_cuts u.target i.nearest i.iso w k
  refine ⟨_,_,u.compose i v,?_,?_⟩
  · intro X
    obtain ⟨Y,e⟩ := m.neighbor q X
    have h := (i.edges _ _).mp e
    rw [Function.comp_apply,cut _ _ h]
    exact u.face_table e w h
  intro X
  obtain ⟨Y,e⟩ := m.neighbor q X
  have h := (i.edges _ _).mp e
  rw [Function.comp_apply,cut _ _ h]
  exact u.face_offset e w h

end ThreePlane.Exchange
