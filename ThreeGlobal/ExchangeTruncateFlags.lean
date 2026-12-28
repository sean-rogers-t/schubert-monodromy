module

public import ThreeGlobal.ExchangeTruncate
public import ThreeGlobal.ExchangeCanonicalFlags

/-!
# Geometric ambiguity with a bounded number of simultaneous solutions

For a saturated level, enlarging its alphabet gives another ordinary
problem realizing exactly the same matrices of global distance ordinals
up to the given arity. The comparison uses the order of distances on the
entire solution set. Their numerical values may differ between problems.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place

variable {xs ys : List (ℕ × ℕ)} {L : ℕ}

/-- Nonconjugate actions with the same tuple observations, using numberings
compatible with the given geometric distances. -/
def Indistinguishable {G H Ω Ψ : Type} [Group G] [Group H] (L : ℕ)
    (π : G →* Perm Ω) (xs : List (ℕ × ℕ)) (d : Ω → Ω → ℤ)
    (ρ : H →* Perm Ψ) (ys : List (ℕ × ℕ)) (d' : Ψ → Ψ → ℤ) : Prop :=
  (¬ ∃ e, SameAction π ρ e) ∧
  ∃ z w, OrderedNumbers π xs d z ∧ OrderedNumbers ρ ys d' w ∧
    ∀ t ≤ L, ∀ D : Fin t → Fin t → ℕ,
      (∃ f : Fin t → Ω, ∀ i j, z (f i) (f j) = D i j) ↔
      (∃ g : Fin t → Ψ, ∀ i j, w (g i) (g j) = D i j)

theorem indistinguishable_of_truncate {G H Ω Ψ : Type} [Group G] [Group H]
    {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {d : Ω → Ω → ℤ} {d' : Ψ → Ψ → ℤ}
    (left : ∃ z, OrderedNumbers π xs d z) (right : ∃ w, OrderedNumbers ρ ys d' w)
    (ne : ys ≠ xs) (eq : truncate L xs = truncate L ys) :
    Indistinguishable L π xs d ρ ys d' := by
  obtain ⟨z,a⟩ := left
  obtain ⟨w,b⟩ := right
  refine ⟨?_,z,w,a,b,fun _ le => tuple_iff_of_truncate a.1 b.1 eq le⟩
  rintro ⟨e,s⟩
  exact ne (a.1.tower.unique_of_same b.1.tower s).symm

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}

private theorem orders (s : Shape a n m) (h : Tower (geometricAction K n m a) xs) :
    (∃ z, OrderedNumbers (geometricAction K n m a) xs (rankDistance flagPlane k) z) ∧
    (∃ w, OrderedNumbers (incidenceAction K n m a) xs (rankDistance incidentPlane k) w) := by
  obtain ⟨P⟩ := h.full.nonempty
  exact ordered_flag_numbers s P ((decode_flags s P xs).mpr h)

/-- The alternative shape works uniformly over algebraically closed fields
of characteristic zero for both solution and incidence actions. -/
theorem geometric_alternative (s : Shape a n m) (h : Tower (geometricAction K n m a) xs)
    (large : ∃ p ∈ xs, L*p.2 ≤ p.1) :
    ∃ ys ≠ xs, truncate L xs = truncate L ys ∧
      ∃ ι' : Type, ∃ (_ : Fintype ι') (n' m' k' : ℕ) (b : ι' → Fin k' → ℕ),
      Shape b n' m' ∧ 0 < k' ∧ 0 < m' ∧ (∀ i, ∃ t, 0 < b i t) ∧
      ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F],
        Indistinguishable L (geometricAction K n m a) xs (rankDistance flagPlane k)
          (geometricAction F n' m' b) ys (rankDistance flagPlane k') ∧
        Indistinguishable L (incidenceAction K n m a) xs (rankDistance incidentPlane k)
          (incidenceAction F n' m' b) ys (rankDistance incidentPlane k') := by
  obtain ⟨ys,ne,valid,eq⟩ := truncate_alternative h.parameters large
  obtain ⟨ι',_,n',m',k',b,s',hk,hm,active,all⟩ := realize_list valid
  refine ⟨ys,ne,eq,ι',inferInstance,n',m',k',b,s',hk,hm,active,fun F _ _ _ => ?_⟩
  obtain ⟨flags,inc⟩ := orders s h
  obtain ⟨flags',inc'⟩ := orders s' (all F).1
  exact ⟨indistinguishable_of_truncate flags flags' ne eq,
    indistinguishable_of_truncate inc inc' ne eq⟩

end ThreePlane.Exchange.Wreath.Local
