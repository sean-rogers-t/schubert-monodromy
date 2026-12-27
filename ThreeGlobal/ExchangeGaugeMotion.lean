module

public import ThreeGlobal.ExchangeGaugeEquality
public import ThreeGlobal.ExchangeOrientationAbsolute
public import ThreeGlobal.BranchCoreInertia
public import ThreeGlobal.ExchangeWreathColorStep

/-!
# A simultaneous specialization model in any prescribed ambient chart

All moved packets of the given inertia element use the same homomorphisms,
the same arrows and the same constant ambient frame. Only the graph entries
of the sheets can differ. Shorter comparisons have the full special rank
vector at every vertex.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}
    {f : fixing K ar} {g : PacketChart K r}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {i : L →ₐ[K] E} {x : Entry ι n → R}

namespace PacketChart

structure Motion (g : PacketChart K r) (f : fixing K ar) (j : R →ₐ[K] L)
    (ρ : R →ₐ[K] E) (i : L →ₐ[K] E) (x : Entry ι n → R) (a : ι → Arrows n E) : Prop where
  injective : Function.Injective j
  compares : Compares (coordField K (entries ar)) j.toRingHom
  ordinary : j ∘ x = entries ar
  special : ρ ∘ x = entries a
  height : (entryIdeal K (entries a)).height = 1
  lifts : ∀ H : Fiber ar r, action K ar r f H ≠ H → ∃ U V : g.Graphs R,
    g.evalAt U j = H.val ∧ g.evalAt V j = (action K ar r f H).val ∧
      ∀ v, (V v).map ρ = (U v).map ρ

variable [CharZero K] [Fintype ι] [IsAlgClosed L]

theorem motion (g : PacketChart K r) (q : Problem K ar r) (hf : f ∈ arrowInertia K ar) :
    ∃ (R E : Type) (_ : CommRing R) (_ : Field E) (_ : Algebra K R) (_ : Algebra K E)
      (_ : IsAlgClosed E) (j : R →ₐ[K] L) (ρ : R →ₐ[K] E) (_ : IsLocalHom ρ)
      (i : L →ₐ[K] E) (x : Entry ι n → R) (a : ι → Arrows n E), g.Motion f j ρ i x a := by
  obtain ⟨σ,hs,rfl⟩ := hf
  obtain ⟨T,_,_,_,_,F,_,_,j,w,x,hj,_,hc,ex,ht,lift⟩ := Branch.model hs
  obtain ⟨E,_,_,_,i,h,_⟩ := Branch.common_overfield K L F
  let ρ := h.comp w
  have : IsLocalHom ρ := by
    constructor
    intro z hz
    apply (isUnit_map_iff w z).mp
    exact isUnit_iff_ne_zero.mpr (fun e => hz.ne_zero ((congrArg h e).trans (map_zero h)))
  let a := unpack (ρ ∘ x)
  have ey : ρ ∘ x = entries a := (entries_unpack _).symm
  have ht' : (entryIdeal K (entries a)).height = 1 := by
    rw [← ey,show ρ ∘ x = h ∘ (w ∘ x) from rfl,entryIdeal_map,ht]
  refine ⟨T,E,_,_,_,_,inferInstance,j,ρ,inferInstance,i,x,a,hj,hc,ex,ey,ht',?_⟩
  choose l hl el using lift 1
  let f := restrictToArrows K ar σ
  have hl' (z) : j (l z) = f.val (j z) := by
    have e := hl z
    rw [pow_one] at e
    exact e
  have el' (z) : ρ (l z) = ρ z := congrArg h (el z)
  intro H moved
  obtain ⟨d⟩ := Duo.exists_duo q H j hj ρ hc l hl' el'
  exact d.common_terms g q moved hj i x ex ey ht'

end PacketChart

namespace Branch.Duo

variable [CharZero K] [Fintype ι] [IsAlgClosed L] [IsAlgClosed E] [IsLocalHom ρ]
    {H P : Fiber ar r}

theorem flat_shorter (d : Duo f j ρ H) (e : Duo f j ρ P)
    (q : Problem K ar r) (hf : f ∈ arrowInertia K ar)
    (m : g.Motion f j ρ i x a) (u : action K ar r f H ≠ H) (v : action K ar r f P ≠ P)
    (lt : dist₀ H P < dist₀ (action K ar r f H) P) : Flat d e := by
  have : IsDomain R := Function.Injective.isDomain j m.injective
  have iv : Function.Involutive (action K ar r f) := (q.inertia_signed hf).involutive
  rcases d.flat_or_rev e q m.injective m.compares i x m.ordinary m.special m.height iv u v with h|h
  · exact h
  have le := d.lower e
  rw [Flat,rev_special] at h
  rw [dist₀,dist₀,shift_as_sum,shift_as_sum,h,Pi.sub_apply,Pi.sub_apply] at lt
  exact (lt.not_ge ((sub_le_sub_iff_right _).mpr (le none))).elim

end Branch.Duo
end ThreePlane.Exchange
