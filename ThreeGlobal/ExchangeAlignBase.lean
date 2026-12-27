module

public import ThreeGlobal.BranchBendFlat

/-!
# Local comparison of two pairs of moved packets

A mark distinguishes the chosen end of a swap when reversing the
packet increases a sum dimension somewhere. For two such marks, a
shorter comparison of the marks forces a shorter comparison of the
packets. The four lifts share one branch model. No map between the
two whole fibers is required.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ} {r t : VectorZ ι n}
    {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E}

namespace Branch.Duo

variable {X Y : Fiber ar r} {U V : Fiber ar t}

private theorem Flat.interchange {d : Duo f j ρ X} {e : Duo f j ρ U} (h : Flat d e) :
    Flat e d := by
  rw [Flat,sup_comm U.val,sup_comm e.special]
  exact h

variable [IsDomain R] [IsLocalHom ρ] [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E]

private theorem aligned (d : Duo f j ρ X) (e : Duo f j ρ U)
    (p : Problem K ar r) (q : Problem K ar t)
    (hj : Function.Injective j) (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (i : L →ₐ[K] E) (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    (iv : Function.Involutive (action K ar r f)) (it : Function.Involutive (action K ar t f))
    (mx : action K ar r f X ≠ X) (mu : action K ar t f U ≠ U)
    (ap : ¬ rk (X.val ⊔ U.val) ≥ rk ((action K ar r f X).val ⊔ U.val)) :
    Flat d e := by
  have alt := p.mixed_flat q d e hj hc i x ex ey ht iv it mx mu (fun eq => ap eq.ge)
  apply alt.resolve_right
  intro bad
  apply ap
  rw [show rk _ = _ from bad,rev_special]
  exact d.lower e

theorem compare_aligned (d : Duo f j ρ X) (e : Duo f j ρ Y)
    (u : Duo f j ρ U) (v : Duo f j ρ V) (p : Problem K ar r) (q : Problem K ar t)
    (hj : Function.Injective j) (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (i : L →ₐ[K] E) (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    (iv : Function.Involutive (action K ar r f)) (it : Function.Involutive (action K ar t f))
    (mx : action K ar r f X ≠ X) (my : action K ar r f Y ≠ Y)
    (mu : action K ar t f U ≠ U) (mv : action K ar t f V ≠ V)
    (ap : ¬ rk (X.val ⊔ U.val) ≥ rk ((action K ar r f X).val ⊔ U.val))
    (bp : ¬ rk (Y.val ⊔ V.val) ≥ rk ((action K ar r f Y).val ⊔ V.val))
    (lt : dist₀ U V < dist₀ U (action K ar t f V)) :
    dist₀ X Y < dist₀ X (action K ar r f Y) := by
  have xu := d.aligned u p q hj hc i x ex ey ht iv it mx mu ap
  have yv := e.aligned v p q hj hc i x ex ey ht iv it my mv bp
  have uv : Flat u v := by
    apply u.aligned v q q hj hc i x ex ey ht it it mu mv
    intro ge
    rw [← dist₀_invariant f U (action K ar t f V),it,
      dist₀,dist₀,shift_as_sum,shift_as_sum,Pi.sub_apply,Pi.sub_apply] at lt
    exact lt.not_ge ((sub_le_sub_iff_right _).mpr (ge none))
  have op : ¬ Flat (d.rev iv) e :=
    no_odd_square u v d e q p hj hc i x ex ey ht iv mu mv mx my uv xu.interchange yv.interchange
  have xy := (d.flat_or_rev e p hj hc i x ex ey ht iv mx my).resolve_right op
  rw [← dist₀_invariant f X (action K ar r f Y),iv]
  exact xy.strict p iv op

end Branch.Duo

end ThreePlane.Exchange
