module

public import ThreeGlobal.ExchangeWreathRankData

/-!
# The complete-component step with compatible rank data

The result is conditional on a vertical signed generator and the rank
and comparison laws. The full group conclusion uses the given charts
on the cliques, so there is no residual choice of matching.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H Ω I J Λ Y D K C : Type} [Group G] [Group H] [LinearOrder D] [LinearOrder K]
  [Fintype J] [Fintype Λ] [Nontrivial Y]
  {π : G →* Perm Ω} {q : G →* Perm I} {h : H →* Perm J} {e : Ω ≃ I × Y}
  {d : Ω → Ω → D} {r : I → I → K} {f : Ω → I} {color : Ω → C}
  {g : G} {S : Set G} {b : D} {j : ℕ} {a : I ≃ J × Subsets Λ j} {B : Setoid I}

theorem Colors.discrete_of_rank (c : Colors π e B color)
    (stage : Exact π q (natural Y) e B) (invariant : Invariant q B)
    (proj : ∀ h x, (e (π h x)).1 = q h (e x).1)
    (dist : CliqueDistance (fun x => (e x).1) d b)
    (rank : RankData π (fun x => (e x).1) d b color g S)
    (gens : GeneratorData π q (fun x => (e x).1) d r S)
    (old : Exact q h (subsetAction Λ j) a ⊥) (prev : Full h)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (edges : NearestEdges a r) : B = ⊥ := by
  classical
  have inv (u : G) (hu : u ∈ S) :=
    quotient_involutive (first_surjective e) (proj u) (gens.involutive u hu)
  apply c.discrete stage (fun x y => ⟨swap x y,swap_apply_left _ _⟩)
    proj invariant old prev lo hi gens.generate inv (Z := Prop)
  · intro u hu
    obtain ⟨depends,rules⟩ := rank.dependencies u hu
    exact c.no_internal dist (proj u) (gens.involutive u hu) (rank.specialize u hu) rules
  intro u hu
  obtain ⟨side,sign,v,w,comp⟩ := gens.comparisons u hu
  exact ⟨side,v.oriented edges (inv u hu),
    w.shortens (proj u) (side := side) comp (rank.specialize u hu)⟩

/-- Starting with one signed vertical element, arbitrary charts, and an
already presented nearest family on the index set, obtain both inclusions
of the full wreath action and the recursive full-tower conclusion. -/
theorem Signed.color_stage [Fintype I] [Fintype Y]
    (seed : Signed π f d g) (dist : PreservesDistance π d)
    (proj : ∀ u x, f (π u x) = q u (f x)) (orb : Orbital π f)
    {z : Ω} (hz : π g z ≠ z) (charts : ∀ i, {x // f x = i} ≃ Y)
    (clique : CliqueDistance f d b) (rank : RankData π f d b color g S)
    (gens : GeneratorData π q f d r S)
    (old : Exact q h (subsetAction Λ j) a ⊥) (prev : Full h)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (edges : NearestEdges a r) :
    Exact π q (natural Y) (coordinates f charts) ⊥ ∧ Full π := by
  classical
  have pr : Projects π q f := ⟨fun u => ⟨u,proj u⟩,fun u => ⟨u,proj u⟩⟩
  have tr := pr.transport (natural_by_letters π charts)
  have s := seed.swaps dist pr orb hz charts
  have stage := s.exact tr
  have m := seed.matched_swaps dist pr orb hz s
  have colors := RankData.colors rank m stage
  have eq := colors.discrete_of_rank stage (s.classes_invariant tr) proj clique
    rank gens old prev lo hi edges
  rw [eq] at stage
  have full := exact_of_rechart stage
  exact ⟨full,Iterated.natural (Full.layer prev lo hi old) (invariant_bot q) (fun _ => rfl) full⟩

end ThreePlane.Exchange.Wreath
