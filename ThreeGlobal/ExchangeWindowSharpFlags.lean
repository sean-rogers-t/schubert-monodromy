module

public import ThreeGlobal.ExchangeWindowSharp
public import ThreeGlobal.ExchangeTruncateFlags

/-!
# Sharp arity for ordinary Schubert problems

Both the solution action and the incidence action attain the lower bound.
A single alternative problem works simultaneously for both and over every
algebraically closed field of characteristic zero. The observed data are
the supports of the matrices of global distance ordinals.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place

variable {xs ys : List (ℕ × ℕ)} {L : ℕ}

section Comparison

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {d : Ω → Ω → ℤ} {d' : Ψ → Ψ → ℤ}

/-- The upper bound applies individually to each action. -/
theorem Indistinguishable.lt_arity (h : Indistinguishable L π xs d ρ ys d') :
    L < max 2 (neededArity xs) := by
  obtain ⟨bad,_,_,a,b,same⟩ := h
  exact lt_of_not_ge fun le => bad (action_of_support a.1 b.1 le same)

theorem indistinguishable_iff (left : ∃ z, OrderedNumbers π xs d z)
    (right : ∃ w, OrderedNumbers ρ ys d' w) (lo : 3 ≤ L) :
    Indistinguishable L π xs d ρ ys d' ↔ ys ≠ xs ∧ truncate L xs = truncate L ys := by
  constructor
  · rintro ⟨bad,_,_,a,b,same⟩
    exact ⟨fun eq => bad (a.1.tower.same_of_eq b.1.tower eq.symm),
      (support_iff a.1 b.1 lo).mp same⟩
  exact fun ⟨ne,eq⟩ => indistinguishable_of_truncate left right ne eq

private theorem indistinguishable_tiny (left : ∃ z, OrderedNumbers π xs d z)
    (right : ∃ w, OrderedNumbers ρ ys d' w) (ne : ys ≠ xs) (lt : L < 2) :
    Indistinguishable L π xs d ρ ys d' := by
  obtain ⟨z,a⟩ := left
  obtain ⟨w,b⟩ := right
  refine ⟨?_,z,w,a,b,tiny_support a.1 b.1 (by omega)⟩
  rintro ⟨e,s⟩
  exact ne (a.1.tower.unique_of_same b.1.tower s).symm

end Comparison

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}

/-- Below the threshold one can find a common alternative for both
actions. This includes the one-point action, for which the alternative
is the action on two letters. -/
theorem geometric_alternative_iff (s : Shape a n m) (h : Tower (geometricAction K n m a) xs)
    (L : ℕ) :
    (∃ ys ≠ xs,
      ∃ ι' : Type, ∃ (_ : Fintype ι') (n' m' k' : ℕ) (b : ι' → Fin k' → ℕ),
      Shape b n' m' ∧ 0 < k' ∧ 0 < m' ∧ (∀ i, ∃ t, 0 < b i t) ∧
      ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F],
        Indistinguishable L (geometricAction K n m a) xs (rankDistance flagPlane k)
          (geometricAction F n' m' b) ys (rankDistance flagPlane k') ∧
        Indistinguishable L (incidenceAction K n m a) xs (rankDistance incidentPlane k)
          (incidenceAction F n' m' b) ys (rankDistance incidentPlane k')) ↔
    L < max 2 (neededArity xs) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,both⟩
    exact (both K).1.lt_arity
  intro lt
  by_cases point : xs = []
  · subst xs
    have small : L < 2 := by simpa [neededArity] using lt
    have valid : ∀ p ∈ ([(2,1)] : List (ℕ × ℕ)), 1 ≤ p.2 ∧ 2*p.2 ≤ p.1 := by simp
    obtain ⟨ι',_,n',m',k',b,s',hk,hm,active,all⟩ := realize_list valid
    refine ⟨[(2,1)],by simp,ι',inferInstance,n',m',k',b,s',hk,hm,active,fun F _ _ _ => ?_⟩
    obtain ⟨P⟩ := h.full.nonempty
    obtain ⟨Q⟩ := (all F).1.full.nonempty
    obtain ⟨flags,inc⟩ := ordered_flag_numbers s P ((decode_flags s P _).mpr h)
    obtain ⟨flags',inc'⟩ := ordered_flag_numbers s' Q ((decode_flags s' Q _).mpr (all F).1)
    exact ⟨indistinguishable_tiny flags flags' (by simp) small,
      indistinguishable_tiny inc inc' (by simp) small⟩
  have := three_le_neededArity h.parameters point
  obtain ⟨ys,ne,_,target⟩ :=
    geometric_alternative s h ((lt_neededArity_iff h.parameters L).mp (by omega))
  exact ⟨ys,ne,target⟩

end ThreePlane.Exchange.Wreath.Local
