module

public import ThreeGlobal.ExchangeWreathChildren

/-!
# Separating colors and the shorter-comparison rule

Equality of colors is equivariant. It separates distinct labels in
one clique and identifies matching labels of synchronized cliques.
The geometric shorter-comparison rule is an explicit input.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H I J Λ L Ω Y Z C : Type} [Group G] [Group H]
  {π : G →* Perm Ω} {q : G →* Perm I} {h : H →* Perm J}
  {α : Perm L →* Perm Y} {e : Ω ≃ I × Y} {B : Setoid I}
  {color : Ω → C} {g : G} {side : I → Z}

/-- Only equality of colors, not an action on their ambient type, is needed. -/
structure Colors (π : G →* Perm Ω) (e : Ω ≃ I × Y) (B : Setoid I) (color : Ω → C) : Prop where
  stable : ∀ g u v, color u = color v → color (π g u) = color (π g v)
  separate : ∀ i, Function.Injective (fun x => color (e.symm (i,x)))
  matching : ∀ i k, B.r i k → ∀ x, color (e.symm (i,x)) = color (e.symm (k,x))

/-- For points in different swaps with opposite signs, equal colors
force equal colors on the shorter comparison. -/
def Shortens (π : G →* Perm Ω) (q : G →* Perm I) (e : Ω ≃ I × Y)
    (color : Ω → C) (g : G) (side : I → Z) : Prop :=
  ∀ i k x y, q g i ≠ i → q g k ≠ k → i ≠ k → q g i ≠ k → side i ≠ side k →
    color (e.symm (i,x)) = color (e.symm (k,y)) →
    color (e.symm (i,x)) = color (π g (e.symm (k,y)))

theorem Colors.related [Nontrivial Y] (c : Colors π e B color)
    (stage : Exact π q α e B) (trans : ∀ x y, ∃ p, α p x = y)
    {i k : I} {x y : Y} (eq : color (e.symm (i,x)) = color (e.symm (k,y))) : B.r i k := by
  by_contra ne
  obtain ⟨z,zx⟩ := exists_ne x
  obtain ⟨p,rfl⟩ := trans x z
  obtain ⟨u,hu,off⟩ := stage.isolate i p
  have other := c.stable u _ _ eq
  rw [hu,off k ne] at other
  exact zx (c.separate i (other.trans eq.symm))

theorem Colors.equal_signs [Nontrivial Y] (c : Colors π e B color)
    (stage : Exact π q α e B) (trans : ∀ x y, ∃ p, α p x = y)
    (proj : ∀ g x, (e (π g x)).1 = q g (e x).1)
    (b : Invariant q B) (noInternal : ∀ i, B.r i (q g i) → q g i = i)
    (law : Shortens π q e color g side) (i k : I) (r : B.r i k) (mi : q g i ≠ i) :
    side i = side k := by
  by_contra ne
  have cross : ¬B.r i (q g k) := fun t =>
    mi (noInternal i (B.trans t (B.symm ((b g _ _).mpr r))))
  have mk : q g k ≠ k := fun eq => cross (by rwa [eq])
  have diff : i ≠ k := fun eq => ne (congrArg side eq)
  have other : q g i ≠ k := fun eq => mi (noInternal _ (by rwa [eq]))
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  have eq := law i k x x mi mk diff other ne (c.matching i k r x)
  obtain ⟨δ,σ,_,s⟩ := stage.forward g
  have idx : q δ k = q g k := by
    have rel := s.first (e.symm (k,x))
    rw [proj,e.apply_symm_apply] at rel
    exact rel.symm
  rw [(s k).apply,idx] at eq
  exact cross (c.related stage trans eq)

variable [Fintype J] [Fintype Λ] {j : ℕ} {d : I ≃ J × Subsets Λ j}

/-- The final complementary-children obstruction. Each sign function
belongs to one lifted generator. The projection hypothesis identifies
the two actions of that very element. -/
theorem Colors.discrete [Nontrivial Y] (c : Colors π e B color)
    (stage : Exact π q α e B) (trans : ∀ x y, ∃ p, α p x = y)
    (proj : ∀ g x, (e (π g x)).1 = q g (e x).1) (b : Invariant q B)
    (old : Exact q h (subsetAction Λ j) d ⊥) (prev : Full h)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    {S : Set G} (gen : Generates q S) (inv : ∀ g ∈ S, Function.Involutive (q g))
    (noInternal : ∀ g ∈ S, ∀ i, B.r i (q g i) → q g i = i)
    (signs : ∀ g ∈ S, ∃ side : I → Z,
      Oriented q d g side ∧ Shortens π q e color g side) : B = ⊥ := by
  apply old.discrete_of_generators prev lo hi b gen inv noInternal (Z := Z)
  intro g hg
  obtain ⟨side,u,v⟩ := signs g hg
  exact ⟨side,u,c.equal_signs stage trans proj b (noInternal g hg) v⟩

theorem Colors.full [Fintype I] [Fintype Y] [Nontrivial Y] (c : Colors π e B color)
    (stage : Exact π q (MonoidHom.id (Perm Y)) e B)
    (proj : ∀ g x, (e (π g x)).1 = q g (e x).1) (b : Invariant q B)
    (old : Exact q h (subsetAction Λ j) d ⊥) (prev : Full h)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    {S : Set G} (gen : Generates q S) (inv : ∀ g ∈ S, Function.Involutive (q g))
    (noInternal : ∀ g ∈ S, ∀ i, B.r i (q g i) → q g i = i)
    (signs : ∀ g ∈ S, ∃ side : I → Z,
      Oriented q d g side ∧ Shortens π q e color g side) : Full π := by
  classical
  have eq := c.discrete stage (fun x y => ⟨swap x y,swap_apply_left _ _⟩)
    proj b old prev lo hi gen inv noInternal signs
  exact Iterated.natural (Full.layer prev lo hi old) b (fun _ => eq) stage

end ThreePlane.Exchange.Wreath
