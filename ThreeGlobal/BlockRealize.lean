module

public import ThreeGlobal.BlockEquations

/-!
# Realization and recovery of labeled configurations

For every finite family of points, the matrix system over the algebraic
closure of the flag field realizes precisely the prescribed table of
pair intersections. Repetitions are allowed, in particular on the diagonal.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

variable {L : Type} [Field L] [CharZero L] {P Q : Mat n L} {w : Fin 3 → Mat n L}

theorem meets.dim {b t : ℕ} (h : meets P Q w b t)
    (hb : finrank L (space P) + finrank L (space Q) = b) :
    finrank L ↥(space P ⊓ space Q) = t := by
  have hc := h.2
  rw [joins.trace h.1,← Nat.cast_add] at hc
  have := Nat.cast_injective (R := L) hc
  have := Submodule.finrank_sup_add_finrank_inf_eq (space P) (space Q)
  omega

omit [CharZero L] in
theorem meets_exists {b t : ℕ} (hb : finrank L (space P) + finrank L (space Q) = b)
    (h : finrank L ↥(space P ⊓ space Q) = t) :
    ∃ z, meets P Q z b t := by
  obtain ⟨X,Y,hh⟩ := projection_joins P Q
  refine ⟨![projection (space P ⊔ space Q), X, Y],hh,?_⟩
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (space P) (space Q)
  rw [h,hb] at hc
  change (projection (space P ⊔ space Q)).trace + t = (b : L)
  rw [projection_trace,← Nat.cast_add,hc]

abbrev ground (K ι : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  fun i j => (inputs K n m a i j).map (algebraMap _ (Generic K ι n))

theorem ground_dim (K : Type) [Field K] (hn : n = k + m) (i : ι) (j : Fin k) :
    finrank (Generic K ι n) (space (ground K ι n m a i j)) = prescribedPivots m (a i) j := by
  rw [ground,input_space,steps_dim _ _ hn]

abbrev Points (K ι : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  ↥(solutions (geometricCell K ι n) a m)

def pattern (p : I → Points K ι n m a) : I → I → ℕ := fun i j => (profile (p i) (p j)).1

variable [Fintype ι] [CharZero K] (s : Shape a n m)

include s in
theorem recover_named {W : Values I ι k n (Generic K ι n)} {D : I → I → ℕ}
    (h : fits W a m (ground K ι n m a) D) : ∃ p : I → Points K ι n m a, pattern p = D ∧
      ∀ i, space (W (.inl i)) = (p i).val := by
  let P := fun i : I => W (.inl i)
  have hP (i : I) : finrank (Generic K ι n) (space (P i)) = k := by
    apply Nat.cast_injective (R := Generic K ι n)
    rw [← trace_space (S := P i) (h i).1.1]
    exact (h i).1.2
  have hs (i : I) : Solution (geometricCell K ι n) a m (space (P i)) := by
    refine ⟨hP i,fun l j => ?_⟩
    have hp := ((h i).2.2 l j).dim (congrArg₂ (· + ·) (hP i) (ground_dim K s.size l j))
    unfold ground at hp
    rw [input_space] at hp
    exact hp.ge
  refine ⟨fun i => ⟨_,hs i⟩,?_,fun _ => rfl⟩
  funext i j
  exact ((h i).2.1 j).dim (congrArg₂ (· + ·) (hP i) (hP j))

include s in
theorem recover {W : Values I ι k n (Generic K ι n)} {D : I → I → ℕ}
    (h : fits W a m (ground K ι n m a) D) : ∃ p : I → Points K ι n m a, pattern p = D := by
  obtain ⟨p,hp,_⟩ := recover_named s h
  exact ⟨p,hp⟩

include s in
theorem realize_named (p : I → Points K ι n m a) :
    ∃ W, fits W a m (ground K ι n m a) (pattern p) ∧
      ∀ i, space (W (.inl i)) = (p i).val := by
  let P := fun i => projection (p i).val
  have he (i : I) : space (P i) = (p i).val := projection_space _
  have hP (i : I) : finrank (Generic K ι n) (space (P i)) = k := by
    rw [he]
    exact (p i).property.1
  have hj (i j : I) : ∃ z, meets (P i) (P j) z (k+k) (pattern p i j) := by
    refine meets_exists (congrArg₂ (· + ·) (hP i) (hP j)) ?_
    rw [he,he]
    rfl
  have hl (i : I) (l : ι) (j : Fin k) : ∃ z,
      meets (P i) (ground K ι n m a l j) z (k + prescribedPivots m (a l) j) (j.val+1) := by
    refine meets_exists (congrArg₂ (· + ·) (hP i) (ground_dim K s.size l j)) ?_
    rw [he,ground,input_space]
    exact exact_generic s (p i) l j
  choose u hu using hj
  choose v hv using hl
  let W : Values I ι k n (Generic K ι n) := fun z => match z with
    | .inl i => P i
    | .inr (i,.inl j,t) => u i j t
    | .inr (i,.inr (l,j),t) => v i l j t
  refine ⟨W,fun i => ⟨⟨projection_idem _,?_⟩,hu i,hv i⟩,he⟩
  change (P i).trace = _
  rw [trace_space (S := P i) (projection_idem _),hP]

include s in
theorem realize (p : I → Points K ι n m a) :
    ∃ W, fits W a m (ground K ι n m a) (pattern p) := by
  obtain ⟨W,hW,_⟩ := realize_named s p
  exact ⟨W,hW⟩

end ThreePlane.Blocks
