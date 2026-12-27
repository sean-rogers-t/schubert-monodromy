module

public import ThreeGlobal.BranchForgetFiber
public import ThreeGlobal.BranchArrow

/-!
# Forgetting a marked subrepresentation at a regular center

The affine arrow space and the marked incidence chart have equal
dimension. If the marked packet is rigid at a height-one center, that
center remains divisorial under projection. The very same field
automorphism then gives divisorial inertia on the unmarked arrows.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch

variable {K L Ω ι : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [Fintype ι] [CharZero K] {n : ℕ}
    {ar : ι → Arrows n L} {a : ι → Arrows n Ω} {r : VectorZ ι n}

namespace PacketChart

variable (g : PacketChart K r)

/-- Keep track of the exact center in the affine arrow space. -/
theorem forget_inertiaAt (q : Problem K ar r) (hr : 0 ≤ r)
    {y : g.Slot → L} (ey : g.recover y = entries ar)
    {t : g.Slot → Ω} (et : g.recover t = entries a)
    (h : HomZero a ⊥ (g.packet (g.graphs t)) (g.packet (g.graphs t)) ⊤)
    {σ : L ≃ₐ[coordField K y] L} (hs : σ ∈ inertiaAt K y t) :
    ∃ τ ∈ inertiaAt K (entries ar) (entries a), ∀ z : L, τ z = σ z := by
  have ht := g.height_recover hr q.zero (inertiaAt_height hs) et h
  have ex := (g.polyRecover_eval y).trans ey
  have eu := (g.polyRecover_eval t).trans et
  rw [← eu] at ht ⊢
  exact inertiaAt_poly q.free ex ht hs

/-- At a rigid specialization the inertia action descends, with no
change of representative on the ambient field. -/
theorem forget_inertia (q : Problem K ar r) (hr : 0 ≤ r)
    {X : g.Graphs L} (hx : preserved ar (g.packet X))
    {t : g.Slot → Ω}
    (h : HomZero (unpack (g.recover t)) ⊥ (g.packet (g.graphs t)) (g.packet (g.graphs t)) ⊤)
    {σ : L ≃ₐ[coordField K (g.parameters X ar)] L}
    (hs : σ ∈ inertiaAt K (g.parameters X ar) t) :
    ∃ f ∈ arrowInertia K ar, ∀ z : L, f.val z = σ z := by
  obtain ⟨τ, ht, e⟩ := g.forget_inertiaAt q hr (g.recover_parameters hx)
    (entries_unpack (g.recover t)).symm h hs
  exact ⟨restrictToArrows K ar τ, ⟨τ, inertiaAt_subset _ _ _ ht, rfl⟩, e⟩

theorem forget_inertia_of_attained (q : Problem K ar r) (hr : 0 ≤ r)
    {X : g.Graphs L} (hx : preserved ar (g.packet X))
    {t : g.Slot → Ω}
    (h : attained (unpack (g.recover t)) (g.packet (g.graphs t)) = ⊤)
    {σ : L ≃ₐ[coordField K (g.parameters X ar)] L}
    (hs : σ ∈ inertiaAt K (g.parameters X ar) t) :
    ∃ f ∈ arrowInertia K ar, ∀ z : L, f.val z = σ z := by
  apply g.forget_inertia q hr hx _ hs
  by_contra hn
  exact attained_ne_of_morphism (g.balanced_recover hr q.zero
    (entries_unpack (g.recover t)).symm) hn h

theorem forget_inertia_of_solves (q : Problem K ar r) (hr : 0 ≤ r)
    {X : g.Graphs L} (hx : preserved ar (g.packet X))
    {t : g.Slot → Ω}
    (h : Solves (unpack (g.recover t)) ⊥ (g.packet (g.graphs t)) (g.packet (g.graphs t)) ⊤)
    {σ : L ≃ₐ[coordField K (g.parameters X ar)] L}
    (hs : σ ∈ inertiaAt K (g.parameters X ar) t) :
    ∃ f ∈ arrowInertia K ar, ∀ z : L, f.val z = σ z := by
  have b := g.balanced_recover hr q.zero (entries_unpack (g.recover t)).symm
  apply g.forget_inertia q hr hx _ hs
  apply homZero_of_solve (bot_preserved _) b.keep b.keep (top_preserved _) bot_le le_top h
  simpa only [rk_bot, rk_top, sub_zero] using b.zero

/-- The same conclusion directly from integral parameters and a local
residue-preserving lift. No algebraic closure hypothesis is required. -/
theorem forget_model {R : Type} [CommRing R] [Algebra K R]
    (q : Problem K ar r) (hr : 0 ≤ r)
    {X : g.Graphs L} (hx : preserved ar (g.packet X))
    (j : R →ₐ[K] L) (hj : Function.Injective j)
    (hc : Compares (coordField K (g.parameters X ar)) j.toRingHom)
    (ρ : R →ₐ[K] Ω) [IsLocalHom ρ] (u : g.Slot → R)
    (eu : j ∘ u = g.parameters X ar) (ht : (entryIdeal K (ρ ∘ u)).height = 1)
    (h : HomZero (unpack (g.recover (ρ ∘ u))) ⊥
      (g.packet (g.graphs (ρ ∘ u))) (g.packet (g.graphs (ρ ∘ u))) ⊤)
    {σ : L ≃ₐ[coordField K (g.parameters X ar)] L}
    (lift : ∀ z : R, ∃ y : R, j y = σ (j z) ∧ ρ y = ρ z) :
    ∃ f ∈ arrowInertia K ar, ∀ z : L, f.val z = σ z := by
  have hi := (g.generic_parameters q.free hr q.zero hx).1
  exact g.forget_inertia q hr hx h (inertiaAt_of_model hi j hj hc ρ u eu ht lift)

end PacketChart

end ThreePlane.Exchange
