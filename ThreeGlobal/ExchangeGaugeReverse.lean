module

public import ThreeGlobal.ExchangeGaugeNearest

/-!
# The reverse comparison at a shorter pair

The tested orientation is fixed before the second generator is given.
The regularity input concerns the shorter pair's displacement only.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch CutField Block

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L}
    {f : fixing K ar} (g : PacketChart K r) {X Y : Fiber ar r}
    [Fintype ι] [CharZero K] [IsAlgClosed L] (q : Problem K ar r)
    (hf : f ∈ arrowInertia K ar) (u : action K ar r f X ≠ X)

include q hf u

theorem swap_divisor :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : IsAlgClosed E)
      (H : Block.Family g.inside E) (Z : Block.Family g.outside E),
      RankDivisor K H Z (shift X.val (action K ar r f X).val) ∧
      entryIdeal K (Sum.elim (values H) (values Z)) =
        incidenceIdeal K g.inside g.outside (shift X.val (action K ar r f X).val) := by
  obtain ⟨R,E,_,_,_,_,_,j,ρ,_,i,x,a,m⟩ := g.motion q hf
  obtain ⟨U,V,hu,hv,red⟩ := m.lifts X u
  have c := m.collision q u hu hv red
  exact ⟨E,_,_,inferInstance,_,_,c.divisor.divisor,c.ideal⟩

variable (v : action K ar r f Y ≠ Y) (edge : Edge b X Y)
    (lt : dist₀ X Y < dist₀ X (action K ar r f Y))

include v edge lt

theorem shorter_inside (reg : RegularAt K g.inside (asInt g.inside - b)) :
    ∃ p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K, Prime p ∧
    incidenceIdeal K g.inside g.outside (shift X.val (action K ar r f X).val) =
      Ideal.span {p} ∧ Depends (Equiv.refl _) true p (asInt g.inside - b) := by
  rw [← opposite_distance q hf] at lt
  obtain ⟨E,_,_,_,a,U,V,s⟩ := g.short_pair q hf u v lt
  obtain ⟨p,pp,h,_⟩ := s.left.divisor.divisor.equation
  have ideal := s.left.ideal.symm.trans h
  rw [← show shift X.val Y.val = b from edge] at reg ⊢
  exact ⟨p,pp,ideal,s.inside ideal (.inr reg)⟩

theorem shorter_outside (reg : RegularAt K g.outside b) :
    ∃ p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K, Prime p ∧
    incidenceIdeal K g.inside g.outside (shift X.val (action K ar r f X).val) =
      Ideal.span {p} ∧ Depends (Equiv.sumComm _ _) false p b := by
  rw [← opposite_distance q hf] at lt
  obtain ⟨E,_,_,_,a,U,V,s⟩ := g.short_pair q hf u v lt
  obtain ⟨p,pp,h,_⟩ := s.left.divisor.divisor.equation
  have ideal := s.left.ideal.symm.trans h
  rw [← show shift X.val Y.val = b from edge] at reg ⊢
  exact ⟨p,pp,ideal,s.outside ideal (.inr reg)⟩

end ThreePlane.Exchange.PacketChart
