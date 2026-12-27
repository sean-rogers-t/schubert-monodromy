module

public import ThreeGlobal.ExchangeExampleFamily
public import ThreeGlobal.ExchangeCount
public import ThreeGlobal.ExchangePermConverse

/-!
# Realization of symmetric subset actions by four Schubert conditions

Use four equal rectangles in Gr(j+j, N+N), with j rows of width N−j.
Every level of the subset action occurs, including a middle level.
For 1 ≤ j ≤ N/2 the rank is j+1, the degree is N choose j,
and primitivity fails precisely at middle levels with j greater than one.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Equiv Finset Letters ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality

variable {N j : ℕ}

theorem realize (K : Type) [Field K] [CharZero K] (hj : j ≤ N) :
    Shape (parts N j) (N+N) (width N j) ∧
    ∃ e : ↥(solutions (geometricCell K (Fin 4) (N+N)) (parts N j) (width N j)) ≃
        Subsets (Fin N) j,
      SameAction (geometricAction K (N+N) (width N j) (parts N j)) (subsetAction (Fin N) j) e := by
  obtain ⟨e,h⟩ := family K N
  refine ⟨shape hj,e j hj,?_⟩
  by_cases hn : 1 ≤ N
  · exact h.same hn hj
  have hz : j = 0 := by omega
  have eq (x y : Subsets (Fin N) j) : x = y := Subtype.ext
    ((card_eq_zero.mp (x.property.trans hz)).trans (card_eq_zero.mp (y.property.trans hz)).symm)
  exact ⟨fun _ => ⟨1,fun _ => eq _ _⟩,fun _ => ⟨1,fun _ => eq _ _⟩⟩

theorem degree (K : Type) [Field K] [CharZero K] (hj : j ≤ N) :
    genericDegree K (N+N) (width N j) (parts N j) = N.choose j := by
  obtain ⟨_,e,_⟩ := realize K hj
  simpa only [Fintype.card_fin] using subset_degree e

theorem rank (hn : 2*j ≤ N) :
    (centers (shape (show j ≤ N by omega))).ncard = j+1 := by
  obtain ⟨s,_,h⟩ := realize ℚ (show j ≤ N by omega)
  exact h.subset_rank s (by rw [Fintype.card_fin]; exact hn)

private theorem primitive_one (N : ℕ) : Primitive (subsetAction (Fin N) 1) := by
  have dis (x y : Subsets (Fin N) 1) (hne : x ≠ y) : (x.val ∩ y.val).card = 0 := by
    obtain ⟨u,hu⟩ := card_eq_one.mp x.property
    obtain ⟨v,hv⟩ := card_eq_one.mp y.property
    have uv : u ≠ v := fun e => hne (Subtype.ext (by rw [hu,hv,e]))
    rw [hu,hv]
    simp [uv]
  intro B hB
  by_cases t : ∀ x y, B.r x y → x = y
  · exact .inl t
  push Not at t
  obtain ⟨x,y,h,ne⟩ := t
  right
  intro u v
  by_cases uv : u = v
  · exact uv ▸ B.refl u
  obtain ⟨p,rfl,rfl⟩ := (subset_pair_iff x y u v).mpr ((dis x y ne).trans (dis u v uv).symm)
  exact hB p x y h

theorem primitive_iff (K : Type) [Field K] [CharZero K] (hj : 1 ≤ j) (hn : 2*j ≤ N) :
    Primitive (geometricAction K (N+N) (width N j) (parts N j)) ↔ (1 < j → 2*j < N) := by
  obtain ⟨_,_,h⟩ := realize K (show j ≤ N by omega)
  by_cases ht : 1 < j
  · have c : 2*j ≤ Fintype.card (Fin N) := by simpa using hn
    have iff := subsetAction_primitive_iff (Λ := Fin N) ht c
    rw [Fintype.card_fin] at iff
    exact ⟨fun p _ => iff.mp (h.primitive p), fun a => h.symm.primitive (iff.mpr (a ht))⟩
  have e : j = 1 := by omega
  exact ⟨fun _ t => (ht t).elim, fun _ => h.symm.primitive (by rw [e]; exact primitive_one N)⟩

/-- Every permitted primitive subset action is the geometric action of
the displayed Schubert shape over any characteristic-zero constant field. -/
theorem primitive_realization (K : Type) [Field K] [CharZero K]
    (hj : 1 ≤ j) (hn : 2*j ≤ N) (ht : 1 < j → 2*j < N) :
    ∃ s : Shape (parts N j) (N+N) (width N j),
      (centers s).ncard = j+1 ∧ genericDegree K (N+N) (width N j) (parts N j) = N.choose j ∧
      Primitive (geometricAction K (N+N) (width N j) (parts N j)) ∧
      ∃ e : Sol K N j ≃ Subsets (Fin N) j,
        SameAction (geometricAction K (N+N) (width N j) (parts N j)) (subsetAction (Fin N) j) e := by
  have le : j ≤ N := by omega
  exact ⟨shape le,rank hn,degree K le,(primitive_iff K hj hn).mpr ht,(realize K le).2⟩

end ThreePlane.Exchange.Four
