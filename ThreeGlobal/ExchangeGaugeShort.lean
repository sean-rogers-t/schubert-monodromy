module

public import ThreeGlobal.ExchangeGaugeChoice

/-!
# Dependence at a shorter comparison of two actual swaps

If the equation is absolute on the tested side, every shorter pair
gives dependence. If the shorter mark has the regularity property, the
same argument works for a different equation on the same side.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart.ShortPair

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch CutField Block

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}
    {f : fixing K ar} {g : PacketChart K r} {U V : g.Graphs E}
    {H P : Fiber ar r} [Fintype ι] [CharZero K] {q : Problem K ar r}
    (s : g.ShortPair q f H P a U V)

include s

theorem same_shift : shift (g.packet U) (g.packet V) = shift H.val P.val := by
  rw [Duo.shift_as_sum,s.flat,shift,rk_inf,s.right.rank]
  abel

theorem exterior :
    euler (rk (g.packet V ⊓ g.packet U)) (dims ι n - rk (g.packet V ⊔ g.packet U)) = 0 :=
  exterior_euler_of_flat q H P s.left.rank s.right.rank s.flat

variable [IsAlgClosed E] {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}
    (ideal : incidenceIdeal K g.inside g.outside (shift H.val (action K ar r f H).val) =
      Ideal.span {p})

include ideal

theorem inside (alt : AbsoluteAt (Equiv.refl _) p ∨
    RegularAt K g.inside (asInt g.inside - shift H.val P.val)) :
    Depends (Equiv.refl _) true p (asInt g.inside - shift H.val P.val) := by
  have d := s.left.divisor
  have h := s.right.divisor.keep
  have rA := (g.inside_slot U V).trans (congrArg (asInt g.inside - ·) s.same_shift)
  rw [← rA]
  apply d.depends_inside q.zero h s.right.rank s.exterior s.left.height s.left.balanced
    s.left.fold (s.left.ideal.trans ideal) s.right.critical
  rcases alt with abs|reg
  · exact .inl (abs E _ d.divisor.left)
  exact .inr (reg E _ _ (g.insidePart_keeps d.keep h) rA d.divisor.left
    (d.free_marks q.zero h s.right.rank s.exterior).1)

theorem outside (alt : AbsoluteAt (Equiv.sumComm _ _) p ∨
    RegularAt K g.outside (shift H.val P.val)) :
    Depends (Equiv.sumComm _ _) false p (shift H.val P.val) := by
  have d := s.left.divisor
  have h := s.right.divisor.keep
  have rA := (g.outside_slot U V).trans s.same_shift
  rw [← rA]
  apply d.depends_outside q.zero h s.right.rank s.exterior s.left.height s.left.balanced
    s.left.fold (s.left.ideal.trans ideal) s.right.critical
  rcases alt with abs|reg
  · exact .inl (abs E _ d.divisor.right)
  exact .inr (reg E _ _ (g.outsidePart_keeps d.keep h) rA d.divisor.right
    (d.free_marks q.zero h s.right.rank s.exterior).2)

end ThreePlane.Exchange.PacketChart.ShortPair
