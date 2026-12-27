module

public import ThreeGlobal.ExchangeStairsComplete
public import ThreeGlobal.ExchangeStairsFaces

/-!
# An aligned degree reduction at every nontrivial packet problem

After a bijective reindexing the smaller problem consists of cuts of
nearest edges. The two projections use the same connected-component
index, and the sum-minus-intersection offset of each mark is measured
at an endpoint in the original, unreindexed problem.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile Letters Equiv Wreath Bundle

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
    [CharZero K] [IsAlgClosed L] {n : ℕ} {ar : ι → Arrows n L}
    {r b t d : VectorZ ι n} {P : Fiber ar r}

variable [IsAlgClosed K]

theorem Problem.noncomplete_stairs (q : Problem K ar r) (m : Minimum ar r b)
    (nc : Missing b P) : ∃ z, Stairs K ar r z b := by
  classical
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  obtain ⟨d,i⟩ := nc.reindex u m
  let := u.target.finite
  let : Finite (Pool d (f P)) := pool_finite
  let := Fintype.ofFinite (Pool d (f P))
  let : Nonempty (Index ar t d) := ⟨index d (f P)⟩
  let := Fintype.ofFinite (Index ar t d)
  obtain ⟨w,lo,hi⟩ := Way.orient u.target i.nearest i.iso (i.missing nc)
  have rect := (u.target.orbital d).rectangular u.target i.iso
  have onto := (u.target.johnson i.nearest i.iso (i.missing nc)).2.2.1
  obtain ⟨e,v,prev,stage,old,near,loc,proj,belongs⟩ :=
    w.layers rect u.target i.nearest i.iso onto lo hi
  let a := Equiv.ofBijective f i.bijective
  have smaller := (w.smaller rect u.target i.nearest i.iso hi).trans_eq
    (Nat.card_congr a).symm
  refine ⟨w.dimension t d,w.problem u.target i.iso,w.positive u.target i.nearest i.iso,
    smaller,Index ar t d,Pool d (f P),inferInstance,inferInstance,w.size d (f P),
    indexAction K ar t d,a.trans e,fun U => (v U).1,prev,by omega,hi,
    stage.pullback (u.same i),?_,?_,proj,?_,?_,.inr ⟨lo,v,fun U => rfl,old⟩⟩
  · intro z x y adj X Y ne
    have edge : Edge b ((a.trans e).symm (z,x)) ((a.trans e).symm (z,y)) := by
      apply (i.edges _ _).mpr
      change Edge d (a (a.symm (e.symm (z,x)))) (a (a.symm (e.symm (z,y))))
      rw [a.apply_symm_apply,a.apply_symm_apply]
      exact near z x y adj
    rw [dist₀,edge]
    exact m.least X Y ne
  · intro g X
    change (e (f (action K ar r g X))).1 = indexAction K ar t d g (e (f X)).1
    rw [loc,loc,u.equivariant,index_action]
  · intro X Y ne
    change (e (f X)).1 ≠ (e (f Y)).1 at ne
    apply m.far q (fun eq => ne (by rw [eq]))
    intro edge
    apply ne
    rw [loc,loc]
    exact index_eq.mpr (.single ((i.edges X Y).mp edge))
  intro U
  obtain ⟨T,W,edge,rfl⟩ := w.occurs u.target i.nearest i.iso U
  obtain ⟨X,rfl⟩ := u.onto T
  obtain ⟨Y,rfl⟩ := u.onto W
  refine ⟨X,?_,u.face_offset ((i.edges X Y).mpr edge) w edge⟩
  exact (loc (f X)).trans (belongs _ _ (w.inc_cut edge)).symm

/-- One strictly smaller positive-degree problem with both actions
aligned on their actual ambient automorphisms and compatible marks. -/
theorem Problem.stairs (q : Problem K ar r) [Nontrivial (Fiber ar r)] :
    ∃ t b, Stairs K ar r t b := by
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨A,_,_⟩ := m.attains
  have step : ∃ t, Stairs K ar r t b :=
    (Classical.em (Missing b A)).elim (q.noncomplete_stairs m) (q.complete_stairs m)
  obtain ⟨t,h⟩ := step
  exact ⟨t,b,h⟩

end ThreePlane.Exchange
