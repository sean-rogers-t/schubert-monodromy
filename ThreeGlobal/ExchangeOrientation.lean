module

public import ThreeGlobal.BranchExposed
public import ThreeGlobal.ExchangeLocal

/-!
# One regular side at a nearest pair in a clique

Fix the first packet and choose adapted coordinates. Over at least one
diagonal block all automorphisms on its relative algebraic closure can
be realized after fixing the adjacent packet as well. This gives a
field-theoretic form of connectedness for the corresponding cut.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame ThreePlane.Cover
open Block Branch Equiv

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {r b t : VectorZ ι n} {ar : ι → Arrows n L} {H P : Fiber ar r}

namespace PacketChart

open scoped IntermediateField.algebraAdjoinAdjoin

private theorem algebraic_entry {A : Type} (x : A → L) (i : A) :
    IsAlgebraic (Algebra.adjoin K (Set.range x)) (x i) :=
  isAlgebraic_algebraMap (A := L)
    (⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : Algebra.adjoin K (Set.range x))

private theorem algebraic_image {A : Type} {x : A → L} {z : L}
    (σ : L ≃ₐ[K] L) (hσ : ∀ i, σ (x i) = x i)
    (ha : IsAlgebraic (coordField K x) z) : IsAlgebraic (coordField K x) (σ z) := by
  let F := coordField K x
  have eq : σ.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i,rfl⟩
    exact hσ i
  let f : L ≃ₐ[F] L := AlgEquiv.ofCommutes σ.toRingEquiv (fun w => DFunLike.congr_fun eq w)
  exact (isAlgebraic_algHom_iff f.toAlgHom f.injective).mpr ha

private theorem separate_sides {A B C : Type} [Finite C] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {x : C → L} (hi : AlgebraicIndependent K x)
    (a : A → C) (b : B → C) (h : ∀ i j, a i ≠ b j)
    (σ : L ≃ₐ[K] L) (hσ : ∀ i, σ (x (a i)) = x (a i)) :
    ∃ τ : L ≃ₐ[K] L, (∀ t, τ (x t) = x t) ∧
      (∀ z, IsAlgebraic (coordField K (x ∘ a)) z → τ z = σ z) ∧
      (∀ z, IsAlgebraic (coordField K (x ∘ b)) z → τ z = z) := by
  classical
  let p := fun c => c ∈ Set.range a
  let u := fun i : {c // p c} => x i.val
  let v := fun j : {c // ¬p c} => x j.val
  let e := Equiv.sumCompl p
  have he : Sum.elim u v = x ∘ e := by
    funext t
    cases t <;> rfl
  have huv : AlgebraicIndependent K (Sum.elim u v) := he.symm ▸ hi.comp e e.injective
  have hs (i) : σ (u i) = u i := by
    rcases i with ⟨_,j,rfl⟩
    exact hσ j
  obtain ⟨τ,hu,hv⟩ := independent_action huv σ hs
  refine ⟨τ,?_,?_,?_⟩
  · intro t
    by_cases ht : p t
    · exact (hu _ (algebraic_entry u ⟨t,ht⟩)).trans (hs ⟨t,ht⟩)
    exact hv _ (algebraic_entry v ⟨t,ht⟩)
  · intro z hz
    apply hu z (Independent.algebraic_mono (Algebra.adjoin_mono ?_)
      (IntermediateField.isAlgebraic_adjoin_iff.mp hz))
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨a i,Set.mem_range_self i⟩,rfl⟩
  · intro z hz
    apply hv z (Independent.algebraic_mono (Algebra.adjoin_mono ?_)
      (IntermediateField.isAlgebraic_adjoin_iff.mp hz))
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨b j,fun ⟨i,e⟩ => h i j e⟩,rfl⟩

/-- The stabilizer of the ordered pair induces the full action over
the specified field on every element algebraic over that field. -/
def PairRegular (K : Type) [Field K] [Algebra K L] {A : Type}
    (x : A → L) (H P : Fiber ar r) : Prop :=
  ∀ σ : L ≃ₐ[K] L, (∀ i, σ (x i) = x i) → ∃ f : fixing K ar,
    action K ar r f H = H ∧ action K ar r f P = P ∧
      ∀ z, IsAlgebraic (coordField K x) z → f.val z = σ z

variable [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {f : Fiber ar r → Fiber ar t}

private theorem exchange_rest (c : CliqueMap K ar r b t f) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b H P) {U V : Fiber ar r}
    (u : Edge b H U) (v : Edge b H V) (up : U ≠ P) (vp : V ≠ P) :
    ∃ k, action K ar r k H = H ∧ action K ar r k P = P ∧ action K ar r k U = V := by
  by_cases eq : U = V
  · exact ⟨1,by simp,by simp,by simpa using eq⟩
  obtain ⟨g,X,s,mv⟩ := vertical_exists.signed _ _ q m t f c
  have hu := ((c.cliques _ _).mpr (Or.inr u)).symm
  have hv := (c.cliques _ _).mpr (Or.inr v)
  have hp := (c.cliques _ _).mpr (Or.inr e)
  obtain ⟨k,w,move⟩ := s.move dist₀_invariant c.projects (c.orbital q) mv (hu.trans hv) eq
  have ne : action K ar r k U ≠ U := by rw [move]; exact Ne.symm eq
  exact ⟨k,w.other_fixed dist₀_invariant (c.orbital q) ne hu (m.ne u).symm
    (by rw [move]; exact (m.ne v).symm),
    w.other_fixed dist₀_invariant (c.orbital q) ne (hu.trans hp) up (by rwa [move]),move⟩

private theorem adjust_pair (c : CliqueMap K ar r b t f) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b H P) {A : Type} {x : A → L}
    (mark : ∀ h : fixing K ar, action K ar r h H = H → ∀ i, h.val (x i) = x i)
    (a d : fixing K ar) (ha : action K ar r a H = H) (hd : action K ar r d H = H)
    (ma : action K ar r a P ≠ P) (md : action K ar r d P ≠ P)
    (silent : ∀ z, IsAlgebraic (coordField K x) z → d.val z = z) :
    ∃ k, action K ar r k H = H ∧ action K ar r k P = P ∧
      ∀ z, IsAlgebraic (coordField K x) z → k.val z = a.val z := by
  have ea := e.transport a
  have ed := e.transport d
  rw [ha] at ea
  rw [hd] at ed
  obtain ⟨g,gh,gp,gm⟩ := exchange_rest c q m e ea ed ma md
  refine ⟨(d*g)⁻¹*(g*a),?_,?_,?_⟩
  · rw [map_mul,map_inv,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_eq,map_mul,map_mul,
      Perm.mul_apply,Perm.mul_apply,ha,gh,hd]
  · rw [map_mul,map_inv,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_eq,map_mul,map_mul,
      Perm.mul_apply,Perm.mul_apply,gp,gm]
  intro z hz
  change (d.val*g.val).symm (g.val (a.val z)) = _
  apply (d.val*g.val).symm_apply_eq.mpr
  exact (silent _ (algebraic_image g.val (mark g gh)
    (algebraic_image a.val (mark a ha) hz))).symm

variable (g : PacketChart K r) {X : g.Graphs L}

omit [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype ι] in
private theorem to_stabilizer (hx : g.packet X = H.val) (σ : L ≃ₐ[K] L)
    (hs : ∀ i, σ (g.parameters X ar i) = g.parameters X ar i) :
    ∃ a : fixing K ar, a.val = σ ∧ action K ar r a H = H := by
  have hp : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  have he : σ ∘ g.parameters X ar = g.parameters X ar := funext hs
  have hσ : σ ∈ fixing K ar := by
    have h := g.recover_map (g.parameters X ar) σ.toAlgHom
    change g.recover (σ ∘ g.parameters X ar) = σ ∘ g.recover (g.parameters X ar) at h
    rw [he,g.recover_parameters hp] at h
    exact fun t => congrFun h.symm t
  refine ⟨⟨σ,hσ⟩,rfl,Subtype.ext ?_⟩
  funext v
  change conjugatePlane σ (H.val v) = H.val v
  rw [← hx,← g.packet_parameters X ar,g.packet_map,he]

/-- At a nearest pair in a clique, the pair stabilizer has the full
Galois action on at least one of the two diagonal blocks. -/
theorem pair_regular (hx : g.packet X = H.val)
    (q : Problem K ar r) (m : Minimum ar r b)
    (c : CliqueMap K ar r b t f) (e : Edge b H P) :
    PairRegular K (values (g.restriction X ar)) H P ∨
    PairRegular K (values (g.quotient X ar)) H P := by
  have hp : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  have hr : 0 ≤ r := H.property.2 ▸ rk_nonneg H.val
  have hi := (g.generic_parameters q.free hr q.zero hp).1
  by_cases h : ∃ d : fixing K ar, action K ar r d H = H ∧ action K ar r d P ≠ P ∧
      ∀ z, IsAlgebraic (coordField K (values (g.restriction X ar))) z → d.val z = z
  · obtain ⟨d,hd,md,silent⟩ := h
    left
    intro σ hσ
    obtain ⟨τ,hτ,eq,_⟩ := separate_sides hi g.inSlot g.outSlot g.slots_disjoint σ hσ
    obtain ⟨a,rfl,ha⟩ := g.to_stabilizer hx τ hτ
    by_cases ma : action K ar r a P = P
    · exact ⟨a,ha,ma,eq⟩
    have mark (k : fixing K ar) (hk : action K ar r k H = H) (i) :
        k.val (values (g.restriction X ar) i) = values (g.restriction X ar) i := by
      apply g.fixed_parameters k.val k.property _ (g.inSlot i)
      rw [hx]
      exact fun v => congrFun (congrArg Subtype.val hk) v
    obtain ⟨k,kh,kp,ka⟩ := adjust_pair c q m e mark a d ha hd ma md silent
    exact ⟨k,kh,kp,fun z hz => (ka z hz).trans (eq z hz)⟩
  right
  intro σ hσ
  obtain ⟨τ,hτ,eq,silent⟩ := separate_sides hi g.outSlot g.inSlot
    (fun i j => Ne.symm (g.slots_disjoint j i)) σ hσ
  obtain ⟨d,rfl,hd⟩ := g.to_stabilizer hx τ hτ
  exact ⟨d,hd,Classical.byContradiction fun md => h ⟨d,hd,md,silent⟩,eq⟩

end PacketChart

/-- The cut admits lifts of every automorphism of the ambient field
fixing the block coordinates, agreeing on all algebraic labels. -/
def CutRegular (K : Type) [Field K] [Algebra K L] {d : ArmVertex ι n → ℕ}
    (M : Family d L) (A : Subspaces d L) : Prop :=
  ∀ σ : L ≃ₐ[K] L, (∀ i, σ (values M i) = values M i) →
    ∃ τ : L ≃ₐ[K] L, (∀ i, τ (values M i) = values M i) ∧
      (∀ v, conjugatePlane τ (A v) = A v) ∧
      ∀ z, IsAlgebraic (coordField K (values M)) z → τ z = σ z

/-- A relatively algebraic scalar defined on the marked block descends
to the unmarked block. -/
theorem CutRegular.descend [CharZero K] [IsAlgClosed L] {d : ArmVertex ι n → ℕ}
    {M : Family d L} {A : Subspaces d L} (h : CutRegular K M A) {z : L}
    (hz : IsAlgebraic (coordField K (values M)) z)
    (fixed : ∀ σ : L ≃ₐ[K] L, (∀ i, σ (values M i) = values M i) →
      (∀ v, conjugatePlane σ (A v) = A v) → σ z = z) :
    z ∈ coordField K (values M) := by
  apply Residual.mem_coord_of_fixed
  intro σ hσ
  obtain ⟨τ,hτ,ha,eq⟩ := h σ hσ
  exact (eq z hz).symm.trans (fixed τ hτ ha)

namespace PacketChart

private theorem fixed_image {i j : ℕ} (σ : L ≃ₐ[K] L)
    {M : Matrix (Fin i) (Fin j) L} (hm : M.map σ.toAlgHom = M)
    (x : Fin j → L) : σ ∘ (M *ᵥ x) = M *ᵥ (σ ∘ x) := by
  have h : σ ∘ (M *ᵥ x) = M.map σ.toAlgHom *ᵥ (σ ∘ x) :=
    funext (σ.toAlgHom.toRingHom.map_mulVec M x)
  rwa [hm] at h

variable (g : PacketChart K r) {X : g.Graphs L}

private theorem preserved_cut {a : fixing K ar} (hx : g.packet X = H.val)
    (ha : action K ar r a H = H) (hp : action K ar r a P = P) :
    (∀ i, a.val (g.parameters X ar i) = g.parameters X ar i) ∧
    (∀ v, conjugatePlane a.val (g.insidePart X P.val v) = g.insidePart X P.val v) ∧
    (∀ v, conjugatePlane a.val (g.outsidePart X P.val v) = g.outsidePart X P.val v) := by
  have hh (v) : conjugatePlane a.val (g.packet X v) = g.packet X v := by
    rw [hx]
    exact congrFun (congrArg Subtype.val ha) v
  have pp (v) (x : Fin (armDim v) → L) (h : x ∈ P.val v) : a.val ∘ x ∈ P.val v := by
    have he : conjugatePlane a.val (P.val v) = P.val v :=
      congrFun (congrArg Subtype.val hp) v
    rw [← he]
    exact ⟨x,h,rfl⟩
  refine ⟨g.fixed_parameters a.val a.property hh,?_,?_⟩
  · intro v
    refine Submodule.eq_of_le_of_finrank_eq ?_ (conjugatePlane_finrank a.val (g.insidePart X P.val v))
    rintro _ ⟨x,hx,rfl⟩
    change g.inc X v *ᵥ (a.val ∘ x) ∈ P.val v
    rw [← fixed_image a.val (g.fixed_inc a.val hh v)]
    exact pp _ _ hx
  intro v
  refine Submodule.eq_of_le_of_finrank_eq ?_ (conjugatePlane_finrank a.val (g.outsidePart X P.val v))
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨a.val ∘ x,pp _ _ hx,(fixed_image a.val (g.fixed_proj a.val hh v) x).symm⟩

theorem cut_inside (hx : g.packet X = H.val)
    (low : PairRegular K (values (g.restriction X ar)) H P) :
    CutRegular K (g.restriction X ar) (g.insidePart X P.val) := by
  intro σ hσ
  obtain ⟨a,ha,hp,eq⟩ := low σ hσ
  obtain ⟨ht,hi,_⟩ := g.preserved_cut hx ha hp
  exact ⟨a.val,fun i => ht (g.inSlot i),hi,eq⟩

theorem cut_outside (hx : g.packet X = H.val)
    (high : PairRegular K (values (g.quotient X ar)) H P) :
    CutRegular K (g.quotient X ar) (g.outsidePart X P.val) := by
  intro σ hσ
  obtain ⟨a,ha,hp,eq⟩ := high σ hσ
  obtain ⟨ht,_,ho⟩ := g.preserved_cut hx ha hp
  exact ⟨a.val,fun i => ht (g.outSlot i),ho,eq⟩

/-- Connected orientation for a complete nearest component. -/
theorem orientation [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {f : Fiber ar r → Fiber ar t} (hx : g.packet X = H.val)
    (q : Problem K ar r) (m : Minimum ar r b)
    (c : CliqueMap K ar r b t f) (e : Edge b H P) :
    CutRegular K (g.restriction X ar) (g.insidePart X P.val) ∨
      CutRegular K (g.quotient X ar) (g.outsidePart X P.val) := by
  exact (g.pair_regular hx q m c e).imp (g.cut_inside hx) (g.cut_outside hx)

end PacketChart

end ThreePlane.Exchange
