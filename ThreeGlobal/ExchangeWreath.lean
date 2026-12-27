module

public import ThreeGlobal.ExchangeWreathSwap
public import ThreeGlobal.ExchangePermConverse

/-!
# Iterated imprimitive wreath actions on subsets

The definition records the actual permutation image on each level.
The parameter controls whether an invariant partition may force equal
permutations of the letters at different indices.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H Q I Ω Ψ Λ Y : Type} [Group G] [Group H] [Group Q]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {B : Setoid I} {allowSync : Bool} {j : ℕ}

/-- Coordinates on the source can always be pulled back along a permutation
isomorphism, even if the acting groups differ. -/
theorem Exact.pullback {f : Ψ ≃ Ω} (h : Exact π q α e B) (a : SameAction ρ π f) :
    Exact ρ q α (f.trans e) B := by
  constructor
  · intro g
    obtain ⟨k,hk⟩ := a.forward g
    obtain ⟨δ,σ,hc,hs⟩ := h.forward k
    refine ⟨δ,σ,hc,fun i y => ?_⟩
    change e (f (ρ g (f.symm (e.symm (i,y))))) = _
    rw [hk,f.apply_symm_apply,hs i]
  intro δ σ hc
  obtain ⟨k,hs⟩ := h.backward δ σ hc
  obtain ⟨g,hg⟩ := a.backward k
  refine ⟨g,fun i y => ?_⟩
  change e (f (ρ g (f.symm (e.symm (i,y))))) = _
  rw [hg,f.apply_symm_apply,hs i]

/-- Start with one point, then add a subset coordinate at each step.
Allowing equal transports on a class is optional. The middle subset
level is allowed in a general wreath presentation. -/
inductive Iterated (allowSync : Bool) : {G Ω : Type} → [Group G] → (G →* Perm Ω) → Prop
  | point {G Ω : Type} [Group G] {π : G →* Perm Ω} (one : ∃ P : Ω, ∀ X, X = P) :
      Iterated allowSync π
  | layer {G Ω Q I Λ : Type} [Group G] [Group Q] [Fintype I] [Fintype Λ]
      {π : G →* Perm Ω} {q : Q →* Perm I} {j : ℕ} {B : Setoid I} {e : Ω ≃ I × Subsets Λ j}
      (previous : Iterated allowSync q) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
      (inv : Invariant q B) (allowed : allowSync = false → B = ⊥)
      (stage : Exact π q (subsetAction Λ j) e B) : Iterated allowSync π

/-- Only singleton classes, so all transports are independently available. -/
abbrev Full (π : G →* Perm Ω) := Iterated false π

/-- The broader recursive class permitting synchronization. -/
abbrev Recursive (π : G →* Perm Ω) := Iterated true π

theorem Iterated.transfer (h : Iterated allowSync π) {f : Ω ≃ Ψ} (a : SameAction π ρ f) :
    Iterated allowSync ρ := by
  cases h with
  | point one =>
    obtain ⟨P,hp⟩ := one
    refine .point ⟨f P,fun X => ?_⟩
    obtain ⟨X,rfl⟩ := f.surjective X
    exact congrArg f (hp X)
  | layer previous lo hi inv allowed stage =>
    exact .layer previous lo hi inv allowed (stage.pullback a.symm)

theorem Iterated.finite (h : Iterated allowSync π) : Finite Ω := by
  cases h with
  | point one =>
    obtain ⟨P,hp⟩ := one
    exact Finite.of_surjective (fun _ : Unit => P) (fun X => ⟨(),(hp X).symm⟩)
  | @layer _ _ _ _ _ _ _ _ _ _ _ _ _ e _ _ _ _ _ _ => exact Finite.of_equiv _ e.symm

theorem Iterated.transitive (h : Iterated allowSync π) (P T : Ω) : ∃ g, π g P = T := by
  induction h with
  | point one =>
    obtain ⟨X,hx⟩ := one
    exact ⟨1,(hx _).trans (hx _).symm⟩
  | @layer _ _ _ _ _ _ _ _ _ _ _ _ _ e _ _ _ _ _ stage ih =>
    obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective P
    obtain ⟨⟨k,z⟩,rfl⟩ := e.symm.surjective T
    obtain ⟨δ,hδ⟩ := ih i k
    obtain ⟨p,hp⟩ := subset_transitive y z
    obtain ⟨g,hg⟩ := stage.backward δ (fun _ => p) (fun _ _ _ => rfl)
    exact ⟨g,e.injective (by rw [e.apply_symm_apply,hg i,hδ,hp])⟩

theorem Full.recursive (h : Full π) : Recursive π := by
  induction h with
  | point one => exact .point one
  | layer _ lo hi inv _ stage ih => exact .layer ih lo hi inv (by simp) stage

theorem Full.layer [Fintype I] [Fintype Λ] (h : Full q)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) {c : Ω ≃ I × Subsets Λ j}
    (stage : Exact π q (subsetAction Λ j) c ⊥) : Full π :=
  Iterated.layer h lo hi (invariant_bot q) (fun _ => rfl) stage

theorem Recursive.layer [Fintype I] [Fintype Λ] (h : Recursive q)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) {c : Ω ≃ I × Subsets Λ j}
    (inv : Invariant q B) (stage : Exact π q (subsetAction Λ j) c B) : Recursive π :=
  Iterated.layer h lo hi inv (by simp) stage

/-- A single subset action is a full wreath tower with just one nontrivial
level. -/
theorem full_of_model (m : SubsetModel π) : Full π := by
  obtain ⟨L,_,r,lo,hi,_,f,hf⟩ := m
  let q := MonoidHom.id (Perm Unit)
  have base : Full q := .point ⟨(),fun _ => rfl⟩
  let c : Ω ≃ Unit × Subsets L r := f.trans (Equiv.punitProd _).symm
  apply Full.layer base lo hi (c := c)
  constructor
  · intro g
    obtain ⟨p,hp⟩ := hf.forward g
    refine ⟨1,fun _ => p,constant_bot _,fun i y => ?_⟩
    change ((),f (π g (f.symm y))) = _
    rw [hp,f.apply_symm_apply]
  intro δ σ _
  obtain ⟨g,hg⟩ := hf.backward (σ ())
  refine ⟨g,fun i y => ?_⟩
  change ((),f (π g (f.symm y))) = _
  rw [hg,f.apply_symm_apply]

end ThreePlane.Exchange.Wreath
