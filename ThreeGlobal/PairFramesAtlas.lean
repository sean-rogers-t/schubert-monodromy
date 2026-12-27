module

public import ThreeGlobal.PairFramesDiagram
public import ThreeGlobal.PairBlocksGaugeLift
public import ThreeGlobal.PairBlocksPointed

/-!
# Pointed flag chains and the homogeneous chart

With the central pair and all arm subspaces fixed on the residue field,
the graph patches at the vertices lift uniquely. The arrow matrices then
change basis at their endpoints. This identifies the pointed tests of
the two subrepresentations with those of the linear chart.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

variable {ι K L A B : Type} {n k : ℕ} {h : ι → Fin (n + 1) → ℕ}
  [Field K] [Field L] [Algebra K L] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] {z : ChainPair h k L}

namespace ArmAtlas

variable (a : ArmAtlas K z) {w : A →ₐ[K] L} {w' : B →ₐ[K] L}

/-- Undoing the gauge changes sends graph lifts to chain lifts. -/
def ofGraph (p : GraphLifts a.pair w) : ChainLifts z w :=
  ⟨a.toChains p.val, by rw [← a.toChains_map, p.property, a.toChains_pair]⟩

theorem ofGraph_bijective (w : A →ₐ[K] L) [IsLocalHom w] :
    Function.Bijective (a.ofGraph (w := w)) := by
  constructor
  · intro p q he
    exact Subtype.ext (a.toChains_injective (congrArg Subtype.val he))
  intro p
  have hl (v) : extend w.toRingHom (p.val.leftAt v) = z.leftAt v := by
    rw [← ChainPair.leftAt_map, p.property]
  have hr (v) : extend w.toRingHom (p.val.rightAt v) = z.rightAt v := by
    rw [← ChainPair.rightAt_map, p.property]
  choose q hq hqL hqR using fun v => (a.ref v).exists_lift w _ _ (p.val.good_leftAt v)
    (p.val.good_rightAt v) (hl v) (hr v)
  let u := a.assemble p.val q hqL hqR
  have hu : a.toChains u = p.val := a.toChains_assemble _ _ _ _
  have hu' : u.map w.toRingHom = a.pair := by
    apply a.toChains_injective
    rw [a.toChains_map, hu, p.property, a.toChains_pair]
  exact ⟨⟨u, hu'⟩, Subtype.ext hu⟩

/-- The graph and pivot charts give coordinates for pointed pairs of chains. -/
def liftEquiv (w : A →ₐ[K] L) [IsLocalHom w] : ChainLifts z w ≃ GraphLifts a.pair w :=
  (Equiv.ofBijective a.ofGraph (a.ofGraph_bijective w)).symm

theorem liftEquiv_symm_natural [IsLocalHom w] [IsLocalHom w']
    (p : GraphLifts a.pair w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    (a.liftEquiv w').symm (p.map f hf) = ((a.liftEquiv w).symm p).map f hf :=
  Subtype.ext (a.toChains_map p.val f)

theorem liftEquiv_natural [IsLocalHom w] [IsLocalHom w']
    (p : ChainLifts z w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    a.liftEquiv w' (p.map f hf) = (a.liftEquiv w p).map f hf := by
  apply (a.liftEquiv w').symm.injective
  rw [Equiv.symm_apply_apply, a.liftEquiv_symm_natural, Equiv.symm_apply_apply]

variable [Fintype ι]

/-- The homogeneous chart represents the pointed chain tests. -/
def pointedChains (w : A →ₐ[K] L) [IsLocalHom w] :
    Pointed (chartMap K a.pair).toRingHom w ≃ ChainLifts z w :=
  (pointedGraph a.pair w).trans (a.liftEquiv w).symm

theorem pointedChains_natural [IsLocalHom w] [IsLocalHom w']
    (p : Pointed (chartMap K a.pair).toRingHom w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    a.pointedChains w' (p.map f hf) = (a.pointedChains w p).map f hf := by
  rw [pointedChains, pointedChains, Equiv.trans_apply, Equiv.trans_apply,
    pointedGraph_natural, a.liftEquiv_symm_natural]

end ArmAtlas

end ThreePlane.Pair
