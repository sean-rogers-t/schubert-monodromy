module

public import ThreeGlobal.BranchArrowMatch

/-!
# The swaps of one inertia permutation form a single orbit

At the generic point of an affine divisor, all pairs exchanged by
the same inertia element are conjugate under automorphisms fixing
the generic arrows. In particular they have one common shift vector.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L}

private theorem send_graph (g : PacketChart K r) (σ : L ≃ₐ[K] L) (A B : g.Graphs L)
    (e : ∀ t, σ (g.graphValues A t) = g.graphValues B t) (v : ArmVertex ι n) :
    conjugatePlane σ (g.packet A v) = g.packet B v := by
  have h : (A v).map σ.toAlgHom = B v := Matrix.ext fun i j => e ⟨v,i,j⟩
  rw [conjugatePlane_eq_fieldImage]
  exact ((g.gauge v).plane_map (A v) σ.toAlgHom).symm.trans (congrArg (g.gauge v).plane h)

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

/-- All ordered swaps of one divisorial inertia permutation lie in a
single orbit under the full action fixing the arrows. -/
theorem Problem.inertia_pair_orbit (q : Problem K ar r) {f : fixing K ar}
    (hf : f ∈ arrowInertia K ar)
    (X Y : Fiber ar r) (hx : action K ar r f X ≠ X) (hy : action K ar r f Y ≠ Y) :
    ∃ g : fixing K ar, action K ar r g X = Y ∧
      action K ar r g (action K ar r f X) = action K ar r f Y := by
  obtain ⟨a, A, B, C, D, ha, hb, hc, hd, he⟩ := q.inertia_mixed_kernel hf X Y hx hy
  have h := a.full_kernel q A B C D (ha.symm ▸ X.property.1)
    (hb.symm ▸ (action K ar r f X).property.1) (hc.symm ▸ Y.property.1)
    (hd.symm ▸ (action K ar r f Y).property.1) (hc.symm ▸ Y.property.2) he
  obtain ⟨σ, hσ⟩ := Moving.move_tuple_of_ker h
  let g : fixing K ar := ⟨σ, fun t => hσ (.inl t)⟩
  refine ⟨g, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [action_val, ← ha, ← hc]
    exact funext (send_graph a σ A C (fun t => hσ (.inr (.inl t))))
  change move g (action K ar r f X).val = _
  rw [← hb, ← hd]
  exact funext (send_graph a σ B D (fun t => hσ (.inr (.inr t))))

/-- The entire vector of displacements agrees across all swaps. -/
theorem Problem.inertia_shift (q : Problem K ar r) {f : fixing K ar}
    (hf : f ∈ arrowInertia K ar)
    (X Y : Fiber ar r) (hx : action K ar r f X ≠ X) (hy : action K ar r f Y ≠ Y) :
    shift X.val (action K ar r f X).val = shift Y.val (action K ar r f Y).val := by
  obtain ⟨g, hg, he⟩ := q.inertia_pair_orbit hf X Y hx hy
  exact (shift_move g X.val (action K ar r f X).val).symm.trans
    (congrArg₂ shift (congrArg Subtype.val hg) (congrArg Subtype.val he))

end ThreePlane.Exchange
