module

public import ThreeGlobal.ExchangeSimple
public import ThreeGlobal.ExchangeConsecutive
public import ThreeGlobal.ExchangeWreathReorder

/-!
# A reduction of the full wreath classification to isolated swaps

No primitivity or connectedness hypothesis enters the induction. The
unresolved input is a single supported transposition for complete nearest
components. In particular the noncomplete step needs no inertia input.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open Wreath

section Coupled

variable {G Ω Ψ I Λ : Type} [Group G] [Fintype I] [Fintype Λ] [Nonempty I]
    {π : G →* Perm Ω} {ρ : G →* Perm Ψ} {q : G →* Perm I}
    {j : ℕ} {e : Ω ≃ I × Subsets Λ j} {f : Ψ ≃ I × Subsets Λ (j-1)}

theorem Consecutive.full (c : Consecutive π ρ q e f)
    (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (small : Full ρ) : Full π := by
  have h (g : G) : ∃ σ, Sends ρ q (subsetAction Λ (j-1)) f g g σ := by
    obtain ⟨σ,_,t⟩ := c.move g
    exact ⟨σ,t⟩
  obtain ⟨hq,hf⟩ := full_reorder (by omega) (by omega) (by omega) h c.inside small
  exact hq.layer (by omega) hi (c.upgrade lo hi hf)

end Coupled

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed K]

theorem Problem.noncomplete_full (q : Problem K ar r) (m : Minimum ar r b)
    (nc : Missing b P)
    (ih : ∀ z, Problem K ar z → 0 < Nat.card (Fiber ar z) →
      Nat.card (Fiber ar z) < Nat.card (Fiber ar r) → Full (action K ar z)) :
    Full (action K ar r) := by
  classical
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  obtain ⟨d,i⟩ := nc.reindex u m
  let := u.target.finite
  let : Finite (Pool d (f P)) := pool_finite
  let := Fintype.ofFinite (Pool d (f P))
  let : Nonempty (Index ar t d) := ⟨index d (f P)⟩
  let := Fintype.ofFinite (Index ar t d)
  obtain ⟨w,l,h⟩ := Way.orient u.target i.nearest i.iso (i.missing nc)
  have rect := (u.target.orbital d).rectangular u.target i.iso
  have card := Nat.card_congr (Equiv.ofBijective f i.bijective)
  have small := ih _ (w.problem u.target i.iso) (w.positive u.target i.nearest i.iso)
    ((w.smaller rect u.target i.nearest i.iso h).trans_eq card.symm)
  have onto := (u.target.johnson i.nearest i.iso (i.missing nc)).2.2.1
  obtain ⟨e,k,c⟩ := w.consecutive rect u.target i.nearest i.iso onto
  exact (c.full l h small).transfer (u.same i).symm

/-- The remaining mathematical input quantifies over ranks on the same
fixed arrows. The single swap must act trivially off the two endpoints. -/
def IsolatedCliques (K : Type) [Field K] [Algebra K L]
    (ar : ι → Arrows n L) : Prop :=
  ∀ r b, Problem K ar r → Minimum ar r b → ∀ P : Fiber ar r,
    ¬ Missing b P → SimpleSwap K ar r b

theorem Problem.full_of_isolated (q : Problem K ar r)
    (seed : IsolatedCliques K ar) (pos : 0 < Nat.card (Fiber ar r)) :
    Full (action K ar r) := by
  classical
  induction r using WellFounded.induction
    (measure (fun t => Nat.card (Fiber ar t))).wf with
  | h r ih =>
    obtain ⟨⟨X⟩,_⟩ := Nat.card_pos_iff.mp pos
    rcases subsingleton_or_nontrivial (Fiber ar r) with trivial|many
    · exact .point ⟨X,fun _ => Subsingleton.elim _ _⟩
    obtain ⟨b,m⟩ := q.minimum
    by_cases nc : Missing b X
    · exact q.noncomplete_full m nc (fun z p hz hl => ih z hl p hz)
    obtain ⟨z,f,c⟩ := q.complete_drop m nc
    have positive : 0 < Nat.card (Fiber ar z) := Nat.card_pos_iff.mpr ⟨⟨f X⟩,c.target.finite⟩
    exact c.lift_full q m (seed r b q m X nc) (ih z (c.smaller q m) c.target positive)

end ThreePlane.Exchange
