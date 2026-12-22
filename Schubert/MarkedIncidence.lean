module

public import Schubert.BasedLift
public import Schubert.GrassField

@[expose] public section

/-! # The global marked incidence problem

An input has prescribed quotient rank c i, so a special condition of
weight a i has c i = k + m - (1 + (m - a i)). Lines are Grassmannian
submodules of quotient rank k + m - 1. Throughout the line comparison
we require a positive ambient dimension. The source includes the lines
themselves, with neither a generator nor a chart specified.
-/

noncomputable section
namespace Schubert.Global
open Descent Module

abbrev Inputs (R α β : Type*) [CommRing R] {ι : Type*} (c : ι → ℕ) :=
  ∀ i, Plane R α β (c i)

abbrev Line (R α β : Type*) [CommRing R] [Fintype α] [Fintype β] :=
  Plane R α β (Fintype.card α + Fintype.card β - 1)

abbrev ChoiceOfLines {R α β ι : Type*} [CommRing R] [Fintype α] [Fintype β]
    {c : ι → ℕ} (B : Inputs R α β c) (H : Plane R α β (Fintype.card β)) :=
  ∀ i, {L : Line R α β // L.toSubmodule ≤ H.toSubmodule ⊓ (B i).toSubmodule}

abbrev Fiber {R α β ι : Type*} [CommRing R] [Fintype α] [Fintype β] {c : ι → ℕ}
    (B : Inputs R α β c) :=
  Σ H : Plane R α β (Fintype.card β), ChoiceOfLines B H

abbrev Total (R α β : Type*) [CommRing R] [Fintype α] [Fintype β] {ι : Type*} (c : ι → ℕ) :=
  Σ B : Inputs R α β c, Fiber B

variable {R α β ι : Type*} [CommRing R] [Fintype α] [Fintype β] {c : ι → ℕ}

def project (p : Total R α β c) : Inputs R α β c := p.1

def fiberEquiv (B : Inputs R α β c) : Fiber B ≃ {x : Total R α β c // project x = B} where
  toFun p := ⟨⟨B,p⟩,rfl⟩
  invFun q := q.property ▸ q.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨B',p⟩,h⟩
    change B' = B at h
    subst B'
    rfl

theorem total_ext {p q : Total R α β c} (b : p.1 = q.1) (h : p.2.1 = q.2.1)
    (l : ∀ i, (p.2.2 i).val = (q.2.2 i).val) : p = q := by
  rcases p with ⟨B,H,L⟩
  rcases q with ⟨B',H',L'⟩
  change B = B' at b
  change H = H' at h
  subst B'
  subst H'
  have eq : L = L' := funext fun i => Subtype.ext (l i)
  rw [eq]

variable {K : Type*} [Field K]

theorem solution_dim (H : Plane K α β (Fintype.card β)) :
    finrank K H.toSubmodule = Fintype.card α := by
  have hd := GrassField.dimension H
  rw [finrank_prod,finrank_pi,finrank_pi] at hd
  exact Nat.add_right_cancel hd

theorem line_dim (pos : 0 < Fintype.card α + Fintype.card β) (L : Line K α β) :
    finrank K L.toSubmodule = 1 := by
  have hd := GrassField.dimension L
  rw [finrank_prod,finrank_pi,finrank_pi] at hd
  omega

theorem solution_meets (pos : 0 < Fintype.card α + Fintype.card β)
    {B : Inputs K α β c} (p : Fiber B) (i : ι) :
    Meets p.1.toSubmodule (B i).toSubmodule := by
  obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K (p.2 i).val.toSubmodule by rw [line_dim pos]; exact Nat.zero_lt_one)
  have hm := (p.2 i).property v.property
  exact ⟨v.val,hm.2,hm.1,fun h => hv (Subtype.ext h)⟩

end Schubert.Global
