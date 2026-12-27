module

public import ThreeGlobal.ExchangeClique

/-!
# The recursive decrease in both cases

A complete nearest graph component gives a strictly smaller balanced
problem on the components. A noncomplete one gives a strictly smaller
balanced problem with exactly the same permutation kernel.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


variable [Fintype ι] {f : Fiber ar r → Fiber ar t}

theorem Reindex.complete (i : Reindex b d f) (nc : ¬ Missing b P) :
    ¬ Missing d (f P) := by
  rintro ⟨U,V,h,ne⟩
  obtain ⟨X,rfl⟩ := (i.onPart P).surjective U
  obtain ⟨Y,rfl⟩ := (i.onPart P).surjective V
  exact nc ⟨X,Y,fun e => h (congrArg _ e),mt (i.near X Y).mp ne⟩

theorem Reduction.compose (u : Reduction K ar r b t f) (i : Reindex b d f)
    {z : VectorZ ι n} {g : Fiber ar t → Fiber ar z} (v : CliqueMap K ar t d z g) :
    CliqueMap K ar r b z (g ∘ f) := by
  refine ⟨v.target,fun σ X => ?_,v.onto.comp u.onto,fun X Y => ?_⟩
  · rw [Function.comp_apply,Function.comp_apply,u.equivariant,v.equivariant]
  rw [Function.comp_apply,Function.comp_apply,v.cliques,i.bijective.injective.eq_iff,i.edges]

theorem Reduction.kernel (u : Reduction K ar r b t f) (i : Reindex b d f)
    (g : fixing K ar) : action K ar r g = 1 ↔ action K ar t g = 1 := by
  constructor
  · intro h
    apply Perm.ext
    intro Y
    obtain ⟨X,rfl⟩ := u.onto Y
    rw [← u.equivariant,h,Perm.one_apply,Perm.one_apply]
  · intro h
    apply Perm.ext
    intro X
    apply i.bijective.injective
    rw [u.equivariant,h,Perm.one_apply,Perm.one_apply]

variable [CharZero K] [IsAlgClosed L]

theorem CliqueMap.smaller (c : CliqueMap K ar r b t f) (q : Problem K ar r)
    (m : Minimum ar r b) : Nat.card (Fiber ar t) < Nat.card (Fiber ar r) := by
  classical
  let := q.finite
  let := c.target.finite
  let := Fintype.ofFinite (Fiber ar t)
  let := Fintype.ofFinite (Fiber ar r)
  obtain ⟨X,Y,e⟩ := m.attains
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective f c.onto
    (fun h => m.ne e (h ((c.cliques X Y).mpr (.inr e))))

variable [IsAlgClosed K]

theorem Problem.complete_drop (q : Problem K ar r) (m : Minimum ar r b)
    (complete : ¬ Missing b P) :
    ∃ t, ∃ f : Fiber ar r → Fiber ar t, CliqueMap K ar r b t f := by
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  rcases u.dichotomy m with h|⟨d,i⟩
  · exact ⟨_,f,u.target,u.equivariant,u.onto,h⟩
  have rect := (u.target.orbital d).rectangular u.target i.iso
  obtain ⟨w,k⟩ := unique_at_clique u.target i.nearest i.iso rect (i.complete complete)
  obtain ⟨g,v⟩ := clique_of_unique u.target i.nearest i.iso w k
  exact ⟨_,_,u.compose i v⟩

theorem Problem.noncomplete_drop (q : Problem K ar r) (m : Minimum ar r b)
    (nc : Missing b P) :
    ∃ z, Problem K ar z ∧ 0 < Nat.card (Fiber ar z) ∧
      Nat.card (Fiber ar z) < Nat.card (Fiber ar r) ∧
      ∀ g : fixing K ar, action K ar r g = 1 ↔ action K ar z g = 1 := by
  classical
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  obtain ⟨d,i⟩ := nc.reindex u m
  let := u.target.finite
  let : Finite (Pool d (f P)) := pool_finite
  let := Fintype.ofFinite (Pool d (f P))
  obtain ⟨w,l,h⟩ := Way.orient u.target i.nearest i.iso (i.missing nc)
  have rect := (u.target.orbital d).rectangular u.target i.iso
  have card := Nat.card_congr (Equiv.ofBijective f i.bijective)
  exact ⟨_,w.problem u.target i.iso,w.positive u.target i.nearest i.iso,
    (w.smaller rect u.target i.nearest i.iso h).trans_eq card.symm,
    fun g => (u.kernel i g).trans (w.same_kernel rect u.target i.nearest i.iso l g)⟩

theorem Problem.decrease (q : Problem K ar r) [Nontrivial (Fiber ar r)] :
    ∃ z, Problem K ar z ∧ 0 < Nat.card (Fiber ar z) ∧
      Nat.card (Fiber ar z) < Nat.card (Fiber ar r) ∧
      ((∃ b, Minimum ar r b ∧ ∃ f : Fiber ar r → Fiber ar z, CliqueMap K ar r b z f) ∨
        (∀ g : fixing K ar, action K ar r g = 1 ↔ action K ar z g = 1)) := by
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨P,_,_⟩ := m.attains
  by_cases h : Missing b P
  · obtain ⟨z,p,l,u,k⟩ := q.noncomplete_drop m h
    exact ⟨z,p,l,u,Or.inr k⟩
  obtain ⟨z,f,t⟩ := q.complete_drop m h
  exact ⟨z,t.target,Nat.card_pos_iff.mpr ⟨⟨f P⟩,t.target.finite⟩,t.smaller q m,
    Or.inl ⟨b,m,f,t⟩⟩

end ThreePlane.Exchange
