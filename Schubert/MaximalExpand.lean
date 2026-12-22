module

public import Schubert.MaximalRegular

@[expose] public section

/-!
# Expanding a quotient problem

The input planes from the quotient can all be lifted into a single
complement of the span of the prescribed points. This special choice
preserves every input rank and the regularity of every solution.
-/

noncomputable section
namespace Schubert.Maximal
open Module GrassGraph Intrinsic

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {M : ι → Prop} [DecidablePred M]
  (e : V ≃ₗ[K] W × ({i // M i} → K))
  (Q : {i // ¬ M i} → Submodule K W)

def expand (i : ι) : Submodule K V :=
  if hi : M i then Submodule.span K {axis e ⟨i,hi⟩}
  else (Q ⟨i,hi⟩).map (incl e 0)

theorem prescribed_expand : Prescribed e (expand e Q) :=
  fun j => dite_eq_left j.property

theorem off_axis (j : {i // ¬ M i}) :
    expand e Q j.val = (Q j).map (incl e 0) :=
  dite_eq_right j.property

theorem avoids_expand : Avoids e (expand e Q) := by
  intro j
  rw [off_axis e Q j,Submodule.disjoint_def]
  intro x hx hz
  obtain ⟨y,_,rfl⟩ := Submodule.mem_map.mp hx
  rw [LinearMap.mem_ker,proj_incl] at hz
  rw [hz,map_zero]

theorem reduced_expand : reduced e (expand e Q) = Q := by
  funext j
  have id : (proj e).comp (incl e 0) = LinearMap.id := LinearMap.ext (proj_incl e 0)
  rw [reduced,off_axis e Q j,← Submodule.map_comp,id,Submodule.map_id]

theorem rank_expand {m : ℕ} {a : ι → ℕ} (full : ∀ i, M i → a i = m)
    (rank : ∀ j, finrank K (Q j) + a j.val = m + 1) (i : ι) :
    finrank K (expand e Q i) + a i = m + 1 := by
  by_cases hi : M i
  · rw [expand,dite_eq_left hi,finrank_span_singleton (axis_ne _ _),full i hi,add_comm]
  · rw [expand,dite_eq_right hi,← (Submodule.equivMapOfInjective _ (incl_injective e 0)
      (Q ⟨i,hi⟩)).finrank_eq]
    exact rank ⟨i,hi⟩

variable [Fintype ι] [FiniteDimensional K V] [FiniteDimensional K W]

theorem count_expand {n n' : ℕ} (size : n = n' + Fintype.card {i // M i}) :
    Nat.card (Solutions n (expand e Q)) = Nat.card (Solutions n' Q) := by
  have eq := Nat.card_congr (solutionEquiv e _ (prescribed_expand e Q) (avoids_expand e Q) size)
  rw [reduced_expand] at eq
  exact eq

theorem regular_expand {n n' : ℕ} (size : n = n' + Fintype.card {i // M i})
    (reg : ∀ T : Solutions n' Q, Regular T.val Q) (H : Solutions n (expand e Q)) :
    Regular H.val (expand e Q) := by
  have h := prescribed_expand e Q
  have d := avoids_expand e Q
  have c := (fixed e _ h H.val).mpr (fun j => H.property.2 j.val)
  apply regular_up e _ h d c
  have all : ∀ T : Solutions n' (reduced e (expand e Q)),
      Regular T.val (reduced e (expand e Q)) := by rw [reduced_expand];exact reg
  exact all (solutionEquiv e _ h d size H)

end Schubert.Maximal
