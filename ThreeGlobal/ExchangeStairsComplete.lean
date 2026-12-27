module

public import ThreeGlobal.ExchangeStairsBase

/-!
# Degree decrease across a complete nearest component

The smaller problem is the actual solution set of components. The
first coordinate of every child equals the canonical map on packets.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile Letters Equiv Wreath Bundle

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
    [CharZero K] [IsAlgClosed L] {n : ℕ} {ar : ι → Arrows n L}
    {r b t d : VectorZ ι n} {P : Fiber ar r}

theorem Minimum.far {X Y : Fiber ar r} (m : Minimum ar r b) (q : Problem K ar r)
    (ne : X ≠ Y) (outside : ¬ Edge b X Y) : b none < dist₀ X Y :=
  lt_of_le_of_ne (m.least X Y ne) (fun eq => outside (m.center q eq.symm))

variable [IsAlgClosed K]

theorem Problem.complete_stairs (q : Problem K ar r) (m : Minimum ar r b)
    (nc : ¬ Missing b P) : ∃ t, Stairs K ar r t b := by
  classical
  obtain ⟨t,f,c,_,offset,_⟩ := q.complete_generators m nc
  obtain ⟨A,B,ed⟩ := m.attains
  obtain ⟨g,X,s,mv⟩ := vertical_exists.signed _ _ q m t f c
  let Λ := {X // f X = f A}
  let u : Λ := ⟨A,rfl⟩
  let v : Λ := ⟨B,((c.cliques A B).mpr (Or.inr ed)).symm⟩
  have : Nontrivial Λ := ⟨u,v,fun h => m.ne ed (congrArg Subtype.val h)⟩
  let := q.finite
  let := c.target.finite
  let := Fintype.ofFinite (Fiber ar t)
  let := Fintype.ofFinite Λ
  let a := fun i => (c.equip A i).some.symm
  obtain ⟨D,p,inv,_,stage⟩ := s.exact dist₀_invariant c.projects (c.orbital q) mv a
  have full := q.full (Nat.card_pos_iff.mpr ⟨⟨A⟩,q.finite⟩)
  rw [full.chain.discrete stage.transport inv] at stage
  have positive : 0 < Nat.card (Fiber ar t) := Nat.card_pos_iff.mpr ⟨⟨f A⟩,c.target.finite⟩
  let e := (coordinates f a).trans (prodCongr (Equiv.refl (Fiber ar t)) (singletons Λ))
  refine ⟨t,c.target,positive,c.smaller q m,Fiber ar t,Λ,inferInstance,inferInstance,1,
    action K ar t,e,id,c.target.full positive,by decide,
    by have := Fintype.one_lt_card (α := Λ); omega,
    (exact_of_rechart stage).singletons,?_,c.equivariant,fun _ _ => rfl,?_,?_,
    .inl ⟨rfl,Function.bijective_id⟩⟩
  · intro z x y adj U V ne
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
  · intro U V ne
    change f U ≠ f V at ne
    exact m.far q (fun eq => ne (congrArg f eq)) (fun h => ne ((c.cliques _ _).mpr (.inr h)))
  intro U
  obtain ⟨Y,rfl⟩ := c.onto U
  exact ⟨Y,rfl,offset Y⟩

end ThreePlane.Exchange
