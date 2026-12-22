module

public import Schubert.BValCircle
public import Schubert.BValSeam
public import Schubert.BValSign
public import Schubert.BValJump

@[expose] public section

/-!
# Even branch count from topology alone

Every adjacent pair of arc matchings differs. Otherwise a single
matching would label the sheets on a punctured neighborhood of the
branch value, contradicting the two opposite points on a small circle
in a square chart. The one-point drop in fiber size makes each jump a
transposition. The exterior matchings coincide, so the number is even.
-/

noncomputable section
namespace Schubert.BVal

open Set Metric Filter Topology OneInput

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {d : ℕ} {p : Y → X} {D : Set X} {T : Finset ℝ}
    {F : Bool → ℝ × ℝ → X} {A : Bool → Fin d → ℝ × ℝ → Y}

theorem Labels.changes (B : Hemispheres D T F) (L : Labels p D F A)
    (cf : ∀ b, ContinuousOn (F b) square) (hD : D.Finite)
    (ram : ∀ b ∈ D, ∃ z, p z = b ∧ IndexTwo p z)
    (C : Arcs T) (m : Fin (T.card+1) → Equiv.Perm (Fin d))
    (matchArc : ∀ j t, t ∈ C.arc j → Agree A (m j) t) (j : Fin T.card) :
    m j.succ ≠ m j.castSucc := by
  intro same
  let t := C.v j.castSucc.succ
  let l := C.v j.castSucc.castSucc
  let r := C.v j.succ.succ
  have hit : t ∈ T := (C.bad t).mpr ⟨j,rfl⟩
  have lt : l < t := C.order Fin.castSucc_lt_succ
  have tr : t < r := by
    unfold t r
    rw [Fin.succ_castSucc]
    exact C.order Fin.castSucc_lt_succ
  obtain ⟨N,near,out,arc⟩ := B.shrink cf hit lt tr (C.vertex_inside _).1
  have along : ∀ s ∈ segment, F true (s,-1) ∈ N → Agree A (m j.castSucc) s := by
    intro s hs hN
    have bound := arc s hs hN
    rcases le_total s t with h|h
    · exact matchArc j.castSucc s ⟨bound.1.le,h⟩
    · rw [← same]
      apply matchArc
      rw [Arcs.arc,← Fin.succ_castSucc]
      exact ⟨h,bound.2.le⟩
  have bad := (B.bad t (Ioo_subset_Icc_self (B.inside t hit))).mpr hit
  obtain ⟨z,over,two⟩ := ram _ bad
  rw [← over] at near
  obtain ⟨S,conn,good,not_inj⟩ := square_circle two near hD
  exact not_inj (L.local_injective B _ out along conn good)

/-- This conclusion uses neither Schubert calculus nor the degree
of a Jacobian determinant. The total space may be disconnected. -/
theorem parity (B : Hemispheres D T F) (L : Labels p D F A)
    (cf : ∀ b, ContinuousOn (F b) (closedBall 0 1)) (hD : D.Finite)
    (size : ∀ b ∈ D, Nat.card (p ⁻¹' {b}) + 1 = d)
    (ram : ∀ b ∈ D, ∃ z, p z = b ∧ IndexTwo p z) : Even D.ncard := by
  obtain ⟨C⟩ := Arcs.exists_of_inside B.inside
  choose m hm using L.on_arc B C
  rw [← B.size]
  exact even_jumps m (L.cycle B C m hm) (L.changes B cf hD ram C m hm) (L.small B size C m hm)

end Schubert.BVal

