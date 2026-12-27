module

public import ThreeGlobal.ExchangeFaceChart

/-!
# A common family of letters

Transport the two coordinate systems using the same choice of one
group element per component. The resulting subset actions have the
same letter permutations on each component, including for elements
which exchange distinct components.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open Wreath Bundle

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Problem.section_exists (q : Problem K ar r) (P : Fiber ar r) :
    Nonempty (Bundle.Section (indexAction K ar r b) (index b P) (stabilizer K b P)) := by
  choose g h using fun i : Index ar r b => q.index_orbit P i
  exact ⟨⟨mem_stabilizer,g,h⟩⟩

/-- Two consecutive subset representations on the very same alphabet. -/
structure Consecutive {G Ω Ψ I Λ : Type} [Group G] (π : G →* Perm Ω)
    (ρ : G →* Perm Ψ) (q : G →* Perm I)
    {j : ℕ} (e : Ω ≃ I × Subsets Λ j) (f : Ψ ≃ I × Subsets Λ (j-1)) : Prop where
  move : ∀ g, ∃ σ, Sends π q (subsetAction Λ j) e g g σ ∧
    Sends ρ q (subsetAction Λ (j-1)) f g g σ
  inside : ∀ i p, ∃ g, At ρ (subsetAction Λ (j-1)) f g i i p

theorem Way.consecutive (w : Way) [Fintype (Pool b P)] (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    (onto : Function.Surjective (poolAction K b P)) :
    ∃ (e : Fiber ar r ≃ Index ar r b × Subsets (Pool b P) (w.size b P))
      (f : w.Faces ar r b ≃ Index ar r b × Subsets (Pool b P) (w.size b P-1)),
      Consecutive (action K ar r) (action K ar (w.dimension r b)) (indexAction K ar r b) e f := by
  obtain ⟨s⟩ := q.section_exists (b := b) P
  obtain ⟨c⟩ := w.old_chart (P := P) rect q m iso
  obtain ⟨d⟩ := w.new_chart (P := P) rect q m iso
  exact ⟨c.product s, d.product s,
    fun g => ⟨_, c.transports s g, d.transports s g⟩,d.local_surj s onto⟩

theorem Consecutive.upgrade {G Ω Ψ I Λ : Type} [Group G] [Fintype Λ]
    {π : G →* Perm Ω} {ρ : G →* Perm Ψ} {q : G →* Perm I}
    {j : ℕ} {e : Ω ≃ I × Subsets Λ j} {f : Ψ ≃ I × Subsets Λ (j-1)}
    {B : Setoid I} (c : Consecutive π ρ q e f) (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (h : Exact ρ q (subsetAction Λ (j-1)) f B) :
    Exact π q (subsetAction Λ j) e B := by
  refine h.lift_subsets ?_ (by omega) (by omega)
  intro g
  obtain ⟨σ,hu,hv⟩ := c.move g
  exact ⟨g,σ,hv,hu⟩

end ThreePlane.Exchange
