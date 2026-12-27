module

public import ThreeGlobal.ExchangeInduction
public import ThreeGlobal.ExchangeWreathSigned
public import ThreeGlobal.ExchangeWreathRecursive
public import ThreeGlobal.ExchangeWreathChain

/-!
# What one coherent involution gives on each clique quotient

Reordering works with synchronized letters as well. A supported swap
is unnecessary for this weaker recursive conclusion.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open Wreath

/-- Central distance on the actual fiber. -/
def dist₀ (X Y : Fiber ar r) : ℤ := shift X.val Y.val none

theorem dist₀_invariant : PreservesDistance (action K ar r) dist₀ := by
  intro g X Y
  rw [dist₀,action_val,action_val,shift_move]
  rfl

variable [Fintype ι] [CharZero K] [IsAlgClosed L] {f : Fiber ar r → Fiber ar t}

theorem CliqueMap.orbital (c : CliqueMap K ar r b t f) (q : Problem K ar r) :
    Wreath.Orbital (action K ar r) f := by
  intro X Y U V e ne h nh
  exact q.orbital b X Y U V (((c.cliques X Y).mp e).resolve_left ne)
    (((c.cliques U V).mp h).resolve_left nh)

theorem CliqueMap.lift_recursive (c : CliqueMap K ar r b t f)
    (q : Problem K ar r) (m : Minimum ar r b) {g : fixing K ar}
    (s : Signed (action K ar r) f dist₀ g) (hx : action K ar r g X ≠ X)
    (small : Recursive (action K ar t)) : Recursive (action K ar r) := by
  classical
  obtain ⟨P,Q,e⟩ := m.attains
  let Λ := {X // f X = f P}
  let u : Λ := ⟨P,rfl⟩
  let v : Λ := ⟨Q,((c.cliques P Q).mpr (Or.inr e)).symm⟩
  have : Nontrivial Λ := ⟨u,v,fun h => m.ne e (congrArg Subtype.val h)⟩
  let := q.finite
  let := c.target.finite
  let := Fintype.ofFinite (Fiber ar t)
  let := Fintype.ofFinite Λ
  let a := fun i => (c.equip P i).some.symm
  exact s.recursive dist₀_invariant c.projects (c.orbital q) hx a small


section Coupled

variable {G Ω Ψ I Λ : Type} [Group G] [Fintype I] [Fintype Λ] [Nonempty I]
    {π : G →* Perm Ω} {ρ : G →* Perm Ψ} {q : G →* Perm I}
    {j : ℕ} {e : Ω ≃ I × Subsets Λ j} {f : Ψ ≃ I × Subsets Λ (j-1)}

theorem Consecutive.recursive (c : Consecutive π ρ q e f)
    (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (small : Recursive ρ) : Recursive π := by
  have h (g : G) : ∃ σ, Sends ρ q (subsetAction Λ (j-1)) f g g σ := by
    obtain ⟨σ,_,t⟩ := c.move g
    exact ⟨σ,t⟩
  refine recursive_lift (d := e) (by omega) (by omega) (by omega) (by omega) hi (transport_self h) c.inside ?_ small
  intro g
  obtain ⟨σ,hu,hv⟩ := c.move g
  exact ⟨g,σ,hv,hu⟩

end Coupled

variable [IsAlgClosed K]

theorem Problem.noncomplete_recursive (q : Problem K ar r) (m : Minimum ar r b)
    (nc : Missing b P)
    (ih : ∀ z, Problem K ar z → 0 < Nat.card (Fiber ar z) →
      Nat.card (Fiber ar z) < Nat.card (Fiber ar r) → Recursive (action K ar z)) :
    Recursive (action K ar r) := by
  classical
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  obtain ⟨d,i⟩ := nc.reindex u m
  let := u.target.finite
  let : Finite (Pool d (f P)) := pool_finite
  let := Fintype.ofFinite (Pool d (f P))
  let : Nonempty (Index ar t d) := ⟨index d (f P)⟩
  let := Fintype.ofFinite (Index ar t d)
  obtain ⟨w,l,h⟩ := Way.orient u.target i.nearest i.iso (i.missing nc)
  have rect := (u.target.orbital d).rectangular u.target i.iso
  have card := Nat.card_congr (Equiv.ofBijective f i.bijective)
  have small := ih _ (w.problem u.target i.iso) (w.positive u.target i.nearest i.iso)
    ((w.smaller rect u.target i.nearest i.iso h).trans_eq card.symm)
  have onto := (u.target.johnson i.nearest i.iso (i.missing nc)).2.2.1
  obtain ⟨e,k,c⟩ := w.consecutive rect u.target i.nearest i.iso onto
  exact (c.recursive l h small).transfer (u.same i).symm


/-- One vertical involution with a consistent choice of closer ends in
every complete component problem. Synchronization is allowed here. -/
def SignedCliques (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L) : Prop :=
  ∀ r b, Problem K ar r → Minimum ar r b → ∀ t (f : Fiber ar r → Fiber ar t),
    CliqueMap K ar r b t f → ∃ g X, Signed (action K ar r) f dist₀ g ∧ action K ar r g X ≠ X

theorem Problem.recursive_of_signed (q : Problem K ar r)
    (seed : SignedCliques K ar) (pos : 0 < Nat.card (Fiber ar r)) :
    Recursive (action K ar r) := by
  classical
  induction r using WellFounded.induction
    (measure (fun t => Nat.card (Fiber ar t))).wf with
  | h r ih =>
    obtain ⟨⟨X⟩,_⟩ := Nat.card_pos_iff.mp pos
    rcases subsingleton_or_nontrivial (Fiber ar r) with trivial|many
    · exact .point ⟨X,fun _ => Subsingleton.elim _ _⟩
    obtain ⟨b,m⟩ := q.minimum
    by_cases nc : Missing b X
    · exact q.noncomplete_recursive m nc (fun z p hz hl => ih z hl p hz)
    obtain ⟨z,f,c⟩ := q.complete_drop m nc
    have positive : 0 < Nat.card (Fiber ar z) := Nat.card_pos_iff.mpr ⟨⟨f X⟩,c.target.finite⟩
    obtain ⟨g,Y,s,moved⟩ := seed r b q m z f c
    exact c.lift_recursive q m s moved (ih z (c.smaller q m) c.target positive)


theorem Problem.full_iff_chain (q : Problem K ar r) (seed : SignedCliques K ar)
    (pos : 0 < Nat.card (Fiber ar r)) :
    Full (action K ar r) ↔ Wreath.Chain (action K ar r) :=
  full_iff.trans (and_iff_right (q.recursive_of_signed seed pos))

end ThreePlane.Exchange
