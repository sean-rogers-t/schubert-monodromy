module

public import ThreeGlobal.BranchExposed
public import ThreeGlobal.ExchangeWreathRankData

/-!
# A final subset layer adapted to minimum central displacement

Reorder on the smaller face action, where the subset layer is primitive.
Lifting the synchronized presentation and then using the chain condition
on the original action also covers the middle subset level.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile Letters Equiv Wreath

section Coupled

variable {G Ω Ψ I Λ : Type} [Group G] [Fintype I] [Fintype Λ] [Nonempty I]
    {π : G →* Perm Ω} {ρ : G →* Perm Ψ} {q : G →* Perm I}
    {j : ℕ} {e : Ω ≃ I × Subsets Λ j} {f : Ψ ≃ I × Subsets Λ (j-1)}

private theorem Consecutive.exact_last (c : Consecutive π ρ q e f)
    (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (inside : ∀ i p, ∃ g, At π (subsetAction Λ j) e g i i p)
    (small : Recursive ρ) (full : Full π) : Full q ∧ Exact π q (subsetAction Λ j) e ⊥ := by
  have tr (g : G) : ∃ σ, Sends ρ q (subsetAction Λ (j-1)) f g g σ := by
    obtain ⟨σ,_,t⟩ := c.move g
    exact ⟨σ,t⟩
  have tr' (g : G) : ∃ σ, Sends π q (subsetAction Λ j) e g g σ := by
    obtain ⟨σ,t,_⟩ := c.move g
    exact ⟨σ,t⟩
  have both : Coupled ρ π q (subsetAction Λ (j-1)) (subsetAction Λ j) f e := by
    intro g
    obtain ⟨σ,h,t⟩ := c.move g
    exact ⟨g,σ,t,h⟩
  obtain ⟨prev,B,p,inv,stage⟩ := recursive_reorder (by omega) (by omega) (by omega)
    (transport_self tr) c.inside small
  have old := stage.lift_subsets (both.renumber p) (by omega) (by omega)
  have := subset_nontrivial (show 1 ≤ j by omega) hi
  rw [full.chain.discrete old.transport inv] at old
  have last := prev.full (full.chain.descend old.transport.projects (first_surjective _))
  exact old.change_full rfl (transport_self tr') inside last

end Coupled

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [IsAlgClosed L]
    [Fintype ι] [CharZero K] {n : ℕ} {ar : ι → Arrows n L} {r b : VectorZ ι n}
    {P : Fiber ar r}

open Bundle

omit [IsAlgClosed K] in
private theorem Way.edge_chart (w : Way) [Fintype (Pool b P)]
    (rect : Rectangular ar r b) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) :
    ∃ c : Chart (action K ar r) (indexAction K ar r b) (index b P)
        (poolAction K b P) (subsetAction _ (w.size b P)),
      ∀ x y, Adj x.val y.val → Edge b (c.place x) (c.place y) := by
  obtain ⟨e,he⟩ := w.coordinates (P := P) rect q m iso
  refine ⟨⟨index b,fun _ _ => rfl, fun y => (e.symm y).val,
    fun _ _ h => e.symm.injective (Subtype.ext h),?_,?_,?_⟩,?_⟩
  · exact fun y => (index_eq.mpr (e.symm y).property).symm
  · intro X h
    let U : Part b P := ⟨X,index_eq.mp h.symm⟩
    exact ⟨e U, by rw [e.symm_apply_apply]⟩
  · intro g y
    change (partAction K b P g (e.symm y)).val = _
    apply congrArg Subtype.val
    symm
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    rw [he,(w.view_tracks (K := K)).map,← he,e.apply_symm_apply]
    rfl
  intro x y adj
  change Near (e.symm x) (e.symm y)
  have view (z) : w.view (e.symm z) = z.val := by rw [← he,e.apply_symm_apply]
  rw [← view x,← view y] at adj
  obtain ⟨u,hu,v,hv,h⟩ := adj
  obtain ⟨U,a,c⟩ := w.lift rect q m iso (e.symm x) u hu v hv
  exact (w.separates rect q m iso (c.unique h)) ▸ a

private theorem Way.present (w : Way) [Fintype (Pool b P)] [Fintype (Index ar r b)]
    [Nonempty (Index ar r b)] (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (onto : Function.Surjective (poolAction K b P))
    (lo : 2 ≤ w.size b P) (hi : 2 * w.size b P ≤ Fintype.card (Pool b P))
    (full : Full (action K ar r)) :
    ∃ e : Fiber ar r ≃ Index ar r b × Subsets (Pool b P) (w.size b P),
      Full (indexAction K ar r b) ∧
      Exact (action K ar r) (indexAction K ar r b) (subsetAction _ (w.size b P)) e ⊥ ∧
      ∀ i x y, Adj x.val y.val → Edge b (e.symm (i,x)) (e.symm (i,y)) := by
  obtain ⟨s⟩ := q.section_exists (b := b) P
  obtain ⟨c,near⟩ := w.edge_chart (P := P) rect q m iso
  obtain ⟨d⟩ := w.new_chart (P := P) rect q m iso
  have con : Consecutive (action K ar r) (action K ar (w.dimension r b))
      (indexAction K ar r b) (c.product s) (d.product s) :=
    ⟨fun g => ⟨_, c.transports s g, d.transports s g⟩, d.local_surj s onto⟩
  have small := (w.problem q iso).recursive (w.positive q m iso)
  obtain ⟨prev,stage⟩ := con.exact_last lo hi (c.local_surj s onto) small full
  refine ⟨c.product s,prev,stage,fun i x y adj => ?_⟩
  rw [Chart.product_inv, Chart.product_inv]
  exact Edge.transport (near x y adj) (s.send i)

/-- For a nontrivial full packet action, a final layer can be chosen so
that every Johnson edge lies at minimum central distance. -/
theorem Problem.present (q : Problem K ar r) (many : Nontrivial (Fiber ar r))
    (full : Full (action K ar r)) :
    ∃ (J Λ H : Type) (_ : Fintype J) (_ : Fintype Λ) (_ : Group H)
      (p : H →* Perm J) (j : ℕ) (a : Fiber ar r ≃ J × Subsets Λ j),
      Exact (action K ar r) p (subsetAction Λ j) a ⊥ ∧ Full p ∧ 1 ≤ j ∧
      2*j ≤ Fintype.card Λ ∧ NearestEdges a dist₀ := by
  classical
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨P,Q,ed⟩ := m.attains
  by_cases nc : Missing b P
  · obtain ⟨t,f,u⟩ := q.reduce m.attains
    obtain ⟨d,i⟩ := nc.reindex u m
    let := u.target.finite
    let : Finite (Pool d (f P)) := pool_finite
    let := Fintype.ofFinite (Pool d (f P))
    let : Nonempty (Index ar t d) := ⟨index d (f P)⟩
    let := Fintype.ofFinite (Index ar t d)
    obtain ⟨w,l,h⟩ := Way.orient u.target i.nearest i.iso (i.missing nc)
    have rect := (u.target.orbital d).rectangular u.target i.iso
    have onto := (u.target.johnson i.nearest i.iso (i.missing nc)).2.2.1
    obtain ⟨e,prev,stage,near⟩ := w.present rect u.target i.nearest i.iso onto l h
      (full.transfer (u.same i))
    let a := Equiv.ofBijective f i.bijective
    refine ⟨Index ar t d,Pool d (f P),fixing K ar,inferInstance,inferInstance,inferInstance,
      indexAction K ar t d,w.size d (f P),a.trans e,stage.pullback (u.same i),prev,
      by omega,h,?_⟩
    intro z x y adj U V ne
    have edge : Edge b ((a.trans e).symm (z,x)) ((a.trans e).symm (z,y)) := by
      apply (i.edges _ _).mpr
      change Edge d (a (a.symm (e.symm (z,x)))) (a (a.symm (e.symm (z,y))))
      rw [a.apply_symm_apply,a.apply_symm_apply]
      exact near z x y adj
    rw [dist₀,edge]
    exact m.least U V ne
  obtain ⟨t,f,c⟩ := q.complete_drop m nc
  obtain ⟨g,X,s,mv⟩ := vertical_exists.signed _ _ q m t f c
  let Λ := {X // f X = f P}
  let u : Λ := ⟨P,rfl⟩
  let v : Λ := ⟨Q,((c.cliques P Q).mpr (Or.inr ed)).symm⟩
  have : Nontrivial Λ := ⟨u,v,fun h => m.ne ed (congrArg Subtype.val h)⟩
  let := q.finite
  let := c.target.finite
  let := Fintype.ofFinite (Fiber ar t)
  let := Fintype.ofFinite Λ
  let a := fun i => (c.equip P i).some.symm
  obtain ⟨B,p,inv,_,stage⟩ := s.exact dist₀_invariant c.projects (c.orbital q) mv a
  rw [full.chain.discrete stage.transport inv] at stage
  have positive : 0 < Nat.card (Fiber ar t) := Nat.card_pos_iff.mpr ⟨⟨f P⟩,c.target.finite⟩
  have previous := (c.target.recursive positive).full (full.chain.descend c.projects c.onto)
  let e := (coordinates f a).trans (prodCongr (Equiv.refl (Fiber ar t)) (singletons Λ))
  refine ⟨Fiber ar t,Λ,fixing K ar,inferInstance,inferInstance,inferInstance,action K ar t,1,e,
    (exact_of_rechart stage).singletons,previous,by decide,
    by have := Fintype.one_lt_card (α := Λ); omega,?_⟩
  intro z x y adj U V ne
  have same : f (e.symm (z,x)) = f (e.symm (z,y)) := by
    change (e (e.symm (z,x))).1 = (e (e.symm (z,y))).1
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have edge := ((c.cliques _ _).mp same).resolve_left (by
    intro eq
    have xy := (Prod.mk.inj (e.symm.injective eq)).2
    obtain ⟨u,_,v,hv,h⟩ := adj
    exact hv (xy.symm ▸ (h v).mpr (Or.inl rfl)))
  rw [dist₀,edge]
  exact m.least U V ne


end ThreePlane.Exchange
