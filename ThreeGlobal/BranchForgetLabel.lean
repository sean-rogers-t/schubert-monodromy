module

public import ThreeGlobal.BranchForgetPerpTransfer
public import ThreeGlobal.BranchForgetAction
public import ThreeGlobal.ExchangeLocalSupport

/-!
# A divisorial inertia element moving an algebraic label

The diagonal center need only preserve perpendicularity of the two
diagonal blocks. Any divisorial inertia over the block parameters
then gives actual affine arrow inertia with the prescribed action
on every algebraic label.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {r t : VectorZ ι n} {ar : ι → Arrows n L}

namespace PacketChart

variable (g : PacketChart K t)

def labelIndex : Block.Index g.inside ⊕ Block.Index g.outside → g.Slot :=
  Sum.elim g.inSlot g.outSlot

theorem labelIndex_injective : Function.Injective g.labelIndex := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (g.inSlot_injective h)
  · exact (g.slots_disjoint i j h).elim
  · exact (g.slots_disjoint j i h.symm).elim
  exact congrArg Sum.inr (g.outSlot_injective h)

theorem labels_eq (X : g.Graphs L) (ar : ι → Arrows n L) :
    g.parameters X ar ∘ g.labelIndex = g.labels X ar := by
  funext k
  cases k <;> rfl

theorem labelIndex_range : Set.range g.labelIndex = g.diagonal := by
  ext k
  constructor
  · rintro ⟨i | i,rfl⟩ <;> trivial
  rcases k with _ | ⟨b, ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩⟩
  · exact fun h => False.elim h
  · intro _
    obtain ⟨u,rfl⟩ := (g.inIndex (armTarget b)).surjective i
    obtain ⟨v,rfl⟩ := (g.inIndex (armSource b)).surjective j
    exact ⟨.inl ⟨b,u,v⟩,rfl⟩
  · intro _
    obtain ⟨u,rfl⟩ := (g.outIndex (armTarget b)).surjective i
    obtain ⟨v,rfl⟩ := (g.outIndex (armSource b)).surjective j
    exact ⟨.inr ⟨b,u,v⟩,rfl⟩
  exact fun h => False.elim h

theorem diagonalField_eq (X : g.Graphs L) (ar : ι → Arrows n L) :
    g.diagonalField X ar = coordField K (g.labels X ar) := by
  rw [diagonalField,← g.labels_eq,coordField,coordField,
    Set.range_comp,Set.range_comp,Subtype.range_val,g.labelIndex_range]

variable [Fintype ι] [CharZero K]

omit [CharZero K] in
theorem free_labels (q : Problem K ar t) (hr : 0 ≤ t) {X : g.Graphs L}
    (hx : preserved ar (g.packet X)) : AlgebraicIndependent K (g.labels X ar) := by
  rw [← g.labels_eq]
  exact (g.generic_parameters q.free hr q.zero hx).1.comp _ g.labelIndex_injective

variable [IsAlgClosed K] [IsAlgClosed L]

private theorem inertia_pick_eq {I J : Type} [Fintype I] [Fintype J]
    {x : I → L} (hi : AlgebraicIndependent K x) (u : J → I) (hu : Function.Injective u)
    {d : J → L} (ed : x ∘ u = d)
    {v : J → E} {σ : L ≃ₐ[coordField K d] L} (hs : σ ∈ inertiaAt K d v) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (y : I → T),
      entryIdeal K (y ∘ u) = entryIdeal K v ∧
      ∃ τ ∈ inertiaAt K x y, ∀ z, IsAlgebraic (coordField K d) z → τ z = σ z := by
  subst d
  exact inertia_pick hi u hu hs

theorem lift_label_inertia (q : Problem K ar t) {X : g.Graphs L} {T : Fiber ar t}
    (hx : g.packet X = T.val)
    {U : Family g.inside E} {W : Family g.outside E}
    {σ : L ≃ₐ[coordField K (g.labels X ar)] L}
    (hs : σ ∈ inertiaAt K (g.labels X ar) (Sum.elim (values U) (values W)))
    (perp : Perp U W) :
    ∃ h ∈ arrowInertia K ar, action K ar t h T = T ∧
      ∀ z, IsAlgebraic (coordField K (g.labels X ar)) z → h.val z = σ z := by
  have hp : preserved ar (g.packet X) := hx.symm ▸ T.property.1
  have hr := (rk_nonneg T.val).trans_eq T.property.2
  have hi := (g.generic_parameters q.free hr q.zero hp).1
  obtain ⟨Ω,_,_,v,hv,τ,ht,hτ⟩ := inertia_pick_eq hi g.labelIndex g.labelIndex_injective
    (g.labels_eq X ar) hs
  let a := unpack (g.recover v)
  have ea : g.recover v = entries a := (entries_unpack _).symm
  have h : HomZero a ⊥ (g.packet (g.graphs v)) (g.packet (g.graphs v)) ⊤ := by
    apply g.homZero_of_perp (g.preserved_recover ea)
    apply perp.of_ideal (K := K)
    change entryIdeal K (g.labels (g.graphs v) a) = _
    rwa [← g.labels_eq,g.parameters_recover ea]
  obtain ⟨f,hf,e⟩ := g.forget_inertia q hr hp h ht
  refine ⟨f,hf,?_,fun z hz => (e z).trans (hτ z hz)⟩
  have ek : f.val ∘ g.parameters X ar = g.parameters X ar :=
    funext fun k => (e _).trans (τ.commutes (fieldEntries K (g.parameters X ar) k))
  apply Subtype.ext
  rw [action_val, ← hx]
  funext w
  change conjugatePlane f.val (g.packet (g.graphs (g.parameters X ar)) w) = _
  rw [g.packet_map,ek]
  rfl

/-- The label need only be fixed by the common stabilizer of the
marked packet and the point. In particular it may be any rational
function of their graph coordinates and the ambient entries. -/
theorem labeled_inertia (q : Problem K ar t) (_p : Problem K ar r)
    {X : g.Graphs L} {T : Fiber ar t} (hx : g.packet X = T.val)
    (P : Fiber ar r) (z : L) (hz : IsAlgebraic (coordField K (g.labels X ar)) z)
    (label : ∀ f : fixing K ar, action K ar t f T = T → action K ar r f P = P → f.val z = z)
    {U : Family g.inside E} {W : Family g.outside E}
    {σ : L ≃ₐ[coordField K (g.labels X ar)] L}
    (hs : σ ∈ inertiaAt K (g.labels X ar) (Sum.elim (values U) (values W)))
    (ne : σ z ≠ z) (perp : Perp U W) :
    ∃ h ∈ arrowInertia K ar, action K ar t h T = T ∧ action K ar r h P ≠ P := by
  obtain ⟨h,hh,ht,e⟩ := g.lift_label_inertia q hx hs perp
  exact ⟨h,hh,ht,fun hp => ne ((e z hz).symm.trans (label h ht hp))⟩

omit [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype ι] in
theorem fixed_at_mark {X : g.Graphs L} {T : Fiber ar t} (hx : g.packet X = T.val)
    {f : fixing K ar} (hf : action K ar t f T = T) :
    ∀ k, f.val (g.parameters X ar k) = g.parameters X ar k := by
  apply g.fixed_parameters f.val f.property
  intro v
  rw [hx]
  exact congrFun (congrArg Subtype.val hf) v

omit [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype ι] in
theorem fixed_label (a : PacketChart K r)
    {X : g.Graphs L} {T : Fiber ar t} (hx : g.packet X = T.val)
    {Y : a.Graphs L} {P : Fiber ar r} (hy : a.packet Y = P.val)
    {z : L} (hz : z ∈ coordField K (Sum.elim (g.parameters X ar) (a.parameters Y ar)))
    (f : fixing K ar) (ht : action K ar t f T = T) (hp : action K ar r f P = P) :
    f.val z = z := by
  let F := coordField K (Sum.elim (g.parameters X ar) (a.parameters Y ar))
  have eq : f.val.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i | j,rfl⟩
    · exact g.fixed_at_mark hx ht i
    exact a.fixed_at_mark hy hp j
  exact DFunLike.congr_fun eq ⟨z,hz⟩

end PacketChart

end ThreePlane.Exchange
