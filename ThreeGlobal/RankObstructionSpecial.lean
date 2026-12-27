module

public import ThreeGlobal.RankObstructionField
public import ThreeGlobal.ProfileJacobian

/-!
# A codimension-one specialization test

A dependent tuple specializing to one with at most one missing
derivative direction already has the same polynomial relations
as its specialization.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Set ThreePlane.Profile

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

private theorem delete_one [CharZero K] {x w : I → L}
    (dep : ¬AlgebraicIndependent K x)
    (hd : ∀ v : I → L, ∃ (D : Derivation K L L) (t : L), ∀ i, D (x i) + t * w i = v i) :
    ∃ i, AlgebraicIndepOn K x {i}ᶜ := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  rw [algebraicIndependent_iff_separating_derivations] at dep
  obtain ⟨i,hi⟩ := not_forall.mp dep
  obtain ⟨D,t,h⟩ := hd (fun k => if k = i then 1 else 0)
  have ht : t ≠ 0 := by
    rintro rfl
    apply hi
    simp only [zero_mul,add_zero] at h
    exact ⟨D,by simp [h],fun k hk => by simp [h,hk]⟩
  refine ⟨i, (algebraicIndependent_iff_separating_derivations _).mpr ?_⟩
  intro j
  obtain ⟨E,s,g⟩ := hd (fun k => if k = j.val then 1 else 0)
  have hde (k : ({i}ᶜ : Set I)) :
      (t • E - s • D) (x k) = t * (if k.val = j.val then 1 else 0) := by
    have hk : k.val ≠ i := k.prop
    change t * E (x k) - s * D (x k) = _
    rw [← g]
    have he := h k
    rw [ite_eq_right hk] at he
    rw [eq_neg_of_add_eq_zero_left he]
    ring
  refine ⟨t • E - s • D,?_,fun k hk => ?_⟩
  · simpa [hde] using ht
  · exact (hde k).trans (by rw [ite_eq_right (mt Subtype.ext hk),mul_zero])

theorem codim_one_specialization [IsAlgClosed L] [CharZero K] [Finite I]
    {R : Type} [CommRing R] [Algebra K R] (f j : R →ₐ[K] L) (hj : Function.Injective j)
    (y : I → R) (dep : ¬AlgebraicIndependent K (j ∘ y)) (w : I → L)
    (hd : ∀ v : I → L, ∃ (D : Derivation K L L) (t : L), ∀ i, D (f (y i)) + t * w i = v i) :
    ∃ σ : L ≃ₐ[K] L, ∀ i, σ (j (y i)) = f (y i) := by
  have df : ¬AlgebraicIndependent K (f ∘ y) := fun h =>
    dep ((AlgebraicIndependent.of_comp f h).map hj.injOn)
  obtain ⟨i,h⟩ := delete_one (w := w) df hd
  let s : Set I := {i}ᶜ
  let u : s → R := fun k => y k.val
  have hu : AlgebraicIndependent K (f ∘ u) := h
  have hj' : AlgebraicIndepOn K (j ∘ y) s :=
    (AlgebraicIndependent.of_comp f hu).map hj.injOn
  have ha : IsAlgebraic (Algebra.adjoin K (range (j ∘ u))) (j (y i)) := by
    by_contra hn
    apply dep
    have he : range (j ∘ u) = (j ∘ y) '' s := by
      ext x
      exact ⟨by rintro ⟨k,rfl⟩; exact ⟨k.val,k.prop,rfl⟩,
        by rintro ⟨k,hk,rfl⟩; exact ⟨⟨k,hk⟩,rfl⟩⟩
    rw [he] at hn
    have htot := hj'.insert (i := i) hn
    rwa [show insert i s = univ by ext; simp [s,Classical.em],AlgebraicIndepOn.univ] at htot
  let z := fun _ : Unit => y i
  obtain ⟨σ,hσ⟩ := ThreePlane.Moving.move_tuple_of_ker
    (specialized_kernel u z f j hj hu (fun _ => ha)).symm
  refine ⟨σ,fun k => ?_⟩
  by_cases e : k = i
  · subst k
    exact hσ (.inr ())
  exact hσ (.inl ⟨k,e⟩)

end ThreePlane.Exchange.Obstruction
