module

public import ThreeGlobal.BranchLabelRationalSelected
public import ThreeGlobal.BranchForgetLabel

/-!
# Either vertical inertia or a moved horizontal label

Fix a marked solution and an automorphism of the arrows fixing that mark
but moving a second solution. If vertical inertia cannot move the second
solution, one of its moved coordinates yields a moved algebraic label
over the two diagonal blocks, rational on the pair.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open Branch ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} {t r : VectorZ ι n}
    {ar : ι → Arrows n L} (g : PacketChart K t)

theorem fixed_packet {X : g.Graphs L} {T : Fiber ar t} (hx : g.packet X = T.val)
    {f : fixing K ar} (h : ∀ k, f.val (g.parameters X ar k) = g.parameters X ar k) :
    action K ar t f T = T := by
  apply Subtype.ext
  rw [action_val,← hx]
  funext v
  change conjugatePlane f.val (g.packet (g.graphs (g.parameters X ar)) v) = _
  rw [g.packet_map,show f.val ∘ g.parameters X ar = g.parameters X ar from funext h]
  rfl

theorem fixes_entries {X : g.Graphs L} (hx : preserved ar (g.packet X))
    {σ : L ≃ₐ[K] L} (h : ∀ k, σ (g.parameters X ar k) = g.parameters X ar k) :
    ∀ i, σ (entries ar i) = entries ar i := by
  have e := g.recover_map (g.parameters X ar) σ.toAlgHom
  rw [show σ.toAlgHom ∘ g.parameters X ar = g.parameters X ar from funext h,
    g.recover_parameters hx] at e
  exact fun i => congrFun e.symm i

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem horizontal_label (a : PacketChart K r) (q : Problem K ar t) (p : Problem K ar r)
    {X : g.Graphs L} {Y : a.Graphs L} {T : Fiber ar t} {P : Fiber ar r}
    (hx : g.packet X = T.val) (hy : a.packet Y = P.val)
    {f : fixing K ar} (fix : action K ar t f T = T) (ne : action K ar r f P ≠ P) :
    (∃ h ∈ arrowInertia K ar, action K ar t h T = T ∧ action K ar r h P ≠ P) ∨
      ∃ z : L, IsAlgebraic (coordField K (g.labels X ar)) z ∧ f.val z ≠ z ∧
        z ∈ coordField K (Sum.elim (g.parameters X ar) (a.parameters Y ar)) := by
  classical
  by_cases ex : ∃ h ∈ arrowInertia K ar, action K ar t h T = T ∧ action K ar r h P ≠ P
  · exact Or.inl ex
  right
  have ht : preserved ar (g.packet X) := hx.symm ▸ T.property.1
  have hr : 0 ≤ t := (rk_nonneg T.val).trans_eq T.property.2
  have hi := (g.generic_parameters q.free hr q.zero ht).1
  obtain ⟨j,hj⟩ : ∃ j, f.val (a.parameters Y ar j) ≠ a.parameters Y ar j := by
    by_contra! e
    exact ne (a.fixed_packet hy e)
  have rigid (σ : L ≃ₐ[K] L) (h : ∀ k, σ (g.parameters X ar k) = g.parameters X ar k)
      (hd : ∀ z : L, IsAlgebraic (g.diagonalField X ar) z → σ z = z) :
      σ (a.parameters Y ar j) = a.parameters Y ar j := by
    let k : fixing K ar := ⟨σ,g.fixes_entries ht h⟩
    have st : action K ar t k T = T := g.fixed_packet hx h
    have sp : action K ar r k P = P := by
      by_contra hn
      exact ex (g.vertical_inertia q p hx st hd hn)
    exact a.fixed_at_mark hy sp j
  obtain ⟨z,ha,hn,hz⟩ := Residual.selected_label g.diagonal hi rigid
    (τ := f.val) (g.fixed_at_mark hx fix) hj
  refine ⟨z,?_,hn,?_⟩
  · rw [← g.diagonalField_eq]
    exact ha
  apply Residual.mem_coord_of_fixed
  intro σ h
  exact hz σ (fun i => h (.inl i)) (h (.inr j))

end ThreePlane.Exchange.PacketChart
