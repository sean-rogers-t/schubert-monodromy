module

public import ThreeGlobal.BranchMixNorm

/-!
# Flatness in two ranks and the orientation of inertia at a quotient

When a sheet is distinguished from its mate by the marked packet, the
flat mixed branch compares the same ends as in the two individual
problems. All comparisons are made on a common system of first derivatives.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine
open Branch Wreath Equiv
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

def MixedFlat (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r t : VectorZ ι n) : Prop :=
  ∀ {E R : Type} [Field E] [IsAlgClosed E] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra K E] {f : fixing K ar} {j : R →ₐ[K] L} {ρ : R →ₐ[K] E}
    [IsLocalHom ρ] {X : Fiber ar r} {Y : Fiber ar t},
    ∀ (d : Duo f j ρ X) (e : Duo f j ρ Y),
    Function.Injective j → Compares (coordField K (entries ar)) j.toRingHom →
    (L →ₐ[K] E) → ∀ (x : Entry ι n → R), j ∘ x = entries ar →
    ∀ {a : ι → Arrows n E}, ρ ∘ x = entries a → (entryIdeal K (entries a)).height = 1 →
    ∀ (iv : Function.Involutive (action K ar r f)), Function.Involutive (action K ar t f) →
    action K ar r f X ≠ X → action K ar t f Y ≠ Y →
    rk (X.val ⊔ Y.val) ≠ rk ((action K ar r f X).val ⊔ Y.val) →
    Duo.Flat d e ∨ Duo.Flat (d.rev iv) e

namespace Branch.Duo

variable [IsLocalHom ρ]

private theorem flat_first {U : Fiber ar t} (d : Duo f j ρ X) (e : Duo f j ρ U)
    (iv : Function.Involutive (action K ar r f)) (alt : Flat d e ∨ Flat (d.rev iv) e)
    (apart : ¬ rk (X.val ⊔ U.val) ≥ rk ((action K ar r f X).val ⊔ U.val)) : Flat d e := by
  apply alt.resolve_right
  intro op
  apply apart
  rw [show rk _ = _ from op,rev_special]
  exact d.lower e

private theorem flat_same (d : Duo f j ρ X) (e : Duo f j ρ Y)
    (iv : Function.Involutive (action K ar r f)) (alt : Flat d e ∨ Flat (d.rev iv) e)
    {sign : Fiber ar r → Prop} (s : Comparison (action K ar r f) dist₀ sign)
    (mx : action K ar r f X ≠ X) (my : action K ar r f Y ≠ Y)
    (same : sign X = sign Y) : Flat d e := by
  have k := s.shorter (action K ar r f X) Y (by rw [iv]; exact mx.symm) my
    (by rw [← same]; exact s.flip X mx)
  rw [dist₀_invariant f X Y] at k
  apply d.flat_first e iv alt
  intro ge
  rw [dist₀,dist₀,shift_as_sum,shift_as_sum,Pi.sub_apply,Pi.sub_apply] at k
  exact k.not_ge ((sub_le_sub_iff_right _).mpr (ge none))

private theorem flat_opposite (d : Duo f j ρ X) (e : Duo f j ρ Y)
    (iv : Function.Involutive (action K ar r f)) (alt : Flat d e ∨ Flat (d.rev iv) e)
    {sign : Fiber ar r → Prop} (s : Comparison (action K ar r f) dist₀ sign)
    (mx : action K ar r f X ≠ X) (my : action K ar r f Y ≠ Y)
    (op : sign X ≠ sign Y) : Flat (d.rev iv) e := by
  have k := s.shorter X Y mx my op
  rw [← dist₀_invariant f X (action K ar r f Y),iv] at k
  apply alt.resolve_left
  intro st
  have le := (d.rev iv).lower e
  rw [rev_special,← (show rk (X.val ⊔ Y.val) = _ from st)] at le
  rw [dist₀,dist₀,shift_as_sum,shift_as_sum,Pi.sub_apply,Pi.sub_apply] at k
  exact k.not_ge ((sub_le_sub_iff_right _).mpr (le none))

variable [IsDomain R] [Fintype ι] [IsAlgClosed L] [IsAlgClosed E] [CharZero K]

theorem signs_agree (p : Problem K ar r) (q : Problem K ar t) (flat : MixedFlat K ar r t)
    (hj : Function.Injective j) (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (i : L →ₐ[K] E) (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    (D : ∀ X : Fiber ar r, Duo f j ρ X) (F : ∀ U : Fiber ar t, Duo f j ρ U)
    (iv : Function.Involutive (action K ar r f)) (it : Function.Involutive (action K ar t f))
    {sign : Fiber ar r → Prop} {side : Fiber ar t → Prop}
    (s : Comparison (action K ar r f) dist₀ sign) (u : Comparison (action K ar t f) dist₀ side)
    (π : Fiber ar r → Fiber ar t)
    (proj : ∀ X, π (action K ar r f X) = action K ar t f (π X))
    (apart : ∀ X, action K ar t f (π X) ≠ π X →
      ¬ rk (X.val ⊔ (π X).val) ≥ rk ((action K ar r f X).val ⊔ (π X).val)) :
    ∀ X Y, action K ar t f (π X) ≠ π X → action K ar t f (π Y) ≠ π Y →
      side (π X) ≠ side (π Y) → sign X ≠ sign Y := by
  have move (Z) (mz : action K ar t f (π Z) ≠ π Z) : action K ar r f Z ≠ Z :=
    fun eq => mz ((proj Z).symm.trans (congrArg π eq))
  have aligned (Z) (mz : action K ar t f (π Z) ≠ π Z) : Flat (D Z) (F (π Z)) :=
    (D Z).flat_first _ iv (flat _ _ hj hc i x ex ey ht iv it (move Z mz) mz
      (fun eq => apart Z mz eq.ge)) (apart Z mz)
  intro X Y mu mv op same
  have mx := move X mu
  have my := move Y mv
  exact no_odd_square (D X) (D Y) (F (π X)) (F (π Y)) p q hj hc i x ex ey ht it mx my mu mv
    ((D X).flat_same _ iv ((D X).flat_or_rev (D Y) p hj hc i x ex ey ht iv mx my) s mx my same)
    (aligned X mu) (aligned Y mv)
    ((F (π X)).flat_opposite _ it
      ((F (π X)).flat_or_rev (F (π Y)) q hj hc i x ex ey ht it mu mv) u mu mv op)

end Branch.Duo

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

/-- The signs on moved packets and their moved marks give the same
bipartition, without choosing a preferred orientation. -/
theorem Problem.compatible_comparisons (p : Problem K ar r) (q : Problem K ar t)
    (flat : MixedFlat K ar r t) (π : Fiber ar r → Fiber ar t)
    (hf : f ∈ arrowInertia K ar)
    (proj : ∀ X, π (action K ar r f X) = action K ar t f (π X))
    (apart : ∀ X, action K ar t f (π X) ≠ π X →
      ¬ rk (X.val ⊔ (π X).val) ≥ rk ((action K ar r f X).val ⊔ (π X).val))
    {sign : Fiber ar r → Prop} {side : Fiber ar t → Prop}
    (s : Comparison (action K ar r f) dist₀ sign) (u : Comparison (action K ar t f) dist₀ side) :
    ∀ X Y, action K ar t f (π X) ≠ π X → action K ar t f (π Y) ≠ π Y →
      side (π X) ≠ side (π Y) → sign X ≠ sign Y := by
  have iv := (p.inertia_signed hf).involutive
  have it := (q.inertia_signed hf).involutive
  obtain ⟨σ, hs, rfl⟩ := hf
  obtain ⟨T, _, _, _, _, E, _, _, j, w, x, hj, _, hc, ex, ht, lift⟩ := Branch.model hs
  obtain ⟨F, _, _, _, i, h, _⟩ := Branch.common_overfield K L E
  let ρ := h.comp w
  have : IsLocalHom ρ := by
    constructor
    intro z hz
    apply (isUnit_map_iff w z).mp
    exact isUnit_iff_ne_zero.mpr (fun e => hz.ne_zero
      ((congrArg h e).trans (map_zero h)))
  let a := unpack (ρ ∘ x)
  have ey : ρ ∘ x = entries a := (entries_unpack _).symm
  have ht' : (entryIdeal K (entries a)).height = 1 := by
    rw [← ey, show ρ ∘ x = h ∘ (w ∘ x) from rfl, entryIdeal_map, ht]
  choose l hl el using lift 1
  let g := restrictToArrows K ar σ
  have hl' (z) : j (l z) = g.val (j z) := by
    have e := hl z
    rw [pow_one] at e
    exact e
  have el' (z) : ρ (l z) = ρ z := congrArg h (el z)
  let D (X : Fiber ar r) : Duo g j ρ X :=
    Classical.choice (Duo.exists_duo p X j hj ρ hc l hl' el')
  let A (U : Fiber ar t) : Duo g j ρ U :=
    Classical.choice (Duo.exists_duo q U j hj ρ hc l hl' el')
  exact Duo.signs_agree p q flat hj hc i x ex ey ht' D A iv it s u π proj apart

theorem Problem.generatorData [IsAlgClosed K] (p : Problem K ar r) (q : Problem K ar t)
    (flat : MixedFlat K ar r t) (π : Fiber ar r → Fiber ar t)
    (proj : ∀ g X, π (action K ar r g X) = action K ar t g (π X))
    (apart : ∀ g ∈ arrowInertia K ar, ∀ X, action K ar t g (π X) ≠ π X →
      ¬ rk (X.val ⊔ (π X).val) ≥ rk ((action K ar r g X).val ⊔ (π X).val)) :
    GeneratorData (action K ar r) (action K ar t) π dist₀ dist₀ (arrowInertia K ar) := by
  refine ⟨?_,fun g hg => (p.inertia_signed hg).involutive,?_⟩
  · intro g
    obtain ⟨h,hh,eq⟩ := q.interpolate_inertia g
    exact ⟨h,hh,eq.symm⟩
  intro g hg
  obtain ⟨sign,s⟩ := (p.inertia_signed hg).comparison dist₀_invariant
  obtain ⟨side,u⟩ := (q.inertia_signed hg).comparison dist₀_invariant
  exact ⟨side,sign,u,s,p.compatible_comparisons q flat π hg (proj g) (apart g hg) s u⟩

end ThreePlane.Exchange
