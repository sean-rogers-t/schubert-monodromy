module

public import ThreeGlobal.BranchForgetDiagonal
public import ThreeGlobal.BranchForgetInterpolate

/-!
# The action over the two diagonal arrow blocks

An automorphism fixing the marked packet parameters and every element
algebraic over the restriction and quotient entries can be interpolated
on any packet fiber by products of affine arrow inertia fixing the mark.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r t : VectorZ ι n} {ar : ι → Arrows n L}

namespace PacketChart

variable (g : PacketChart K t)

/-- Field of definition of the two diagonal arrow blocks. -/
abbrev diagonalField (X : g.Graphs L) (ar : ι → Arrows n L) :=
  coordField K (g.parameters X ar ∘ (Subtype.val : g.diagonal → g.Slot))

def vertical (X : g.Graphs L) (ar : ι → Arrows n L) : Set (fixing K ar) :=
  {f | f ∈ arrowInertia K ar ∧ ∀ k, f.val (g.parameters X ar k) = g.parameters X ar k}

variable [Fintype ι] [CharZero K]

theorem vertical_closure (q : Problem K ar t) (hr : 0 ≤ t)
    {X : g.Graphs L} (hx : preserved ar (g.packet X))
    {σ : L ≃ₐ[coordField (constants K (g.parameters X ar) g.diagonal)
      (g.parameters X ar ∘ (Subtype.val : ↥(g.diagonalᶜ) → g.Slot))] L}
    (hs : σ ∈ Subgroup.closure (inertia (constants K (g.parameters X ar) g.diagonal)
      (g.parameters X ar ∘ (Subtype.val : ↥(g.diagonalᶜ) → g.Slot)))) :
    ∃ f ∈ Subgroup.closure (g.vertical X ar), ∀ z : L, f.val z = σ z := by
  induction hs using Subgroup.closure_induction with
  | mem σ h =>
    obtain ⟨f,hf,e,ef⟩ := g.forget_vertical q hr hx h
    exact ⟨f,Subgroup.subset_closure ⟨hf,ef⟩,e⟩
  | one => exact ⟨1,Subgroup.one_mem _,fun _ => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,ef⟩ := ha
    obtain ⟨k,hk,ek⟩ := hb
    exact ⟨f*k,Subgroup.mul_mem _ hf hk,fun z => (ef _).trans (congrArg a (ek z))⟩
  | inv a _ ha =>
    obtain ⟨f,hf,ef⟩ := ha
    refine ⟨f⁻¹,Subgroup.inv_mem _ hf,fun z => ?_⟩
    apply a.injective
    exact ((ef _).symm.trans (f.val.apply_symm_apply z)).trans (a.apply_symm_apply z).symm

omit [Fintype ι] [CharZero K] in
theorem algebraic_over_parameters {X : g.Graphs L} (hx : preserved ar (g.packet X))
    {z : L} (ha : IsAlgebraic (Algebra.adjoin K (Set.range (entries ar))) z) :
    IsAlgebraic (coordField K (g.parameters X ar)) z := by
  have h := coordField_poly ((g.polyRecover_eval _).trans (g.recover_parameters hx))
  let A := coordField K (entries ar)
  let B := coordField K (g.parameters X ar)
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (Set.range (entries ar))) A L).mp
    ha).tower_top B

variable [IsAlgClosed L]

theorem vertical_generate (q : Problem K ar t) (hr : 0 ≤ t) (p : Problem K ar r)
    {X : g.Graphs L} (hx : preserved ar (g.packet X))
    (f : fixing K ar) (hX : ∀ k, f.val (g.parameters X ar k) = g.parameters X ar k)
    (hd : ∀ z, IsAlgebraic (g.diagonalField X ar) z → f.val z = z) :
    ∃ h ∈ Subgroup.closure (g.vertical X ar), action K ar r h = action K ar r f := by
  have := p.finite
  choose s hs ha he using p.coordinate_set
  obtain ⟨σ,hσ,e⟩ := interpolate_constants (g.generic_parameters q.free hr q.zero hx).1
    g.diagonal (⋃ P, s P) (Set.finite_iUnion hs) (by
      intro z hz
      obtain ⟨P,hP⟩ := Set.mem_iUnion.mp hz
      exact g.algebraic_over_parameters hx (ha P z hP)) f.val hX hd
  obtain ⟨h,hh,eh⟩ := g.vertical_closure q hr hx hσ
  exact ⟨h,hh,Equiv.Perm.ext fun P =>
    he P h f (fun z hz => (eh z).trans (e z (Set.mem_iUnion.mpr ⟨P,hz⟩)))⟩

/-- If a motion over the constant diagonal blocks moves a point, an
actual affine divisorial inertia element fixing the mark moves it. -/
theorem vertical_inertia (q : Problem K ar t) (p : Problem K ar r)
    {X : g.Graphs L} {T : Fiber ar t} (hx : g.packet X = T.val)
    {P : Fiber ar r} {f : fixing K ar} (hf : action K ar t f T = T)
    (hd : ∀ z, IsAlgebraic (g.diagonalField X ar) z → f.val z = z)
    (ne : action K ar r f P ≠ P) :
    ∃ h ∈ arrowInertia K ar, action K ar t h T = T ∧ action K ar r h P ≠ P := by
  have hp : preserved ar (g.packet X) := hx.symm ▸ T.property.1
  have he (v) : conjugatePlane f.val (g.packet X v) = g.packet X v := by
    rw [hx]
    exact congrFun (congrArg Subtype.val hf) v
  have hX := g.fixed_parameters f.val f.property he
  have hr := (rk_nonneg T.val).trans_eq T.property.2
  obtain ⟨h,hh,eh⟩ := g.vertical_generate q hr p hp f hX hd
  by_contra! han
  have le : Subgroup.closure (g.vertical X ar) ≤
      (MulAction.stabilizer (Equiv.Perm (Fiber ar r)) P).comap (action K ar r) := by
    apply (Subgroup.closure_le _).mpr
    rintro k ⟨hk,ek⟩
    apply han k hk
    apply Subtype.ext
    rw [action_val, ← hx]
    funext v
    change conjugatePlane k.val (g.packet (g.graphs (g.parameters X ar)) v) = _
    rw [g.packet_map, show k.val ∘ g.parameters X ar = g.parameters X ar from funext ek]
    rfl
  exact ne ((DFunLike.congr_fun eh P).symm.trans (le hh))

end PacketChart

end ThreePlane.Exchange
