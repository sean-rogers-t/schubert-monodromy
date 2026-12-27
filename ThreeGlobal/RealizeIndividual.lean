module

public import ThreeGlobal.RealizeJointAction

/-!
# Independent choices in every geometric fiber

No presentation of the inner groups as faithful groups or choices of
restriction maps are required. Only the individual actions on planes
are compared.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv ThreePlane.Frame Wreath

variable {K L F ι κ Y J I P : Type} [Field K] [Field L] [Field F] [Algebra F L]
  [Group P] {d : ℕ} [Algebra (ParameterRing K ι κ d) F]
  {A M : Submodule K (Vector K d)} {steps : ι → J → Set κ} {lower : ι → J → ℕ}
  {k : ℕ} {α : P →* Perm Y} {e : Y ≃ projectedPoints F L A M steps lower k}

structure Individual (α : P →* Perm Y) (e : Y ≃ projectedPoints F L A M steps lower k) :
    Prop where
  forward : ∀ g : L ≃ₐ[F] L, ∃ p, ∀ y, (e (α p y)).val = conjugatePlane g (e y).val
  backward : ∀ p, ∃ g : L ≃ₐ[F] L, ∀ y, (e (α p y)).val = conjugatePlane g (e y).val

theorem Individual.image_hom (h : Individual α e) :
    ∃ f : (L ≃ₐ[F] L) →* α.range, Function.Surjective f ∧
      ∀ g y, (e ((f g).val y)).val = conjugatePlane g (e y).val := by
  choose p hp using h.forward
  let f : (L ≃ₐ[F] L) →* α.range :=
    { toFun := fun g => α.rangeRestrict (p g)
      map_one' := by
        apply Subtype.ext
        apply Perm.ext
        intro y
        apply e.injective
        apply Subtype.ext
        exact (hp 1 y).trans (conjugatePlane_one F _)
      map_mul' := by
        intro g u
        apply Subtype.ext
        apply Perm.ext
        intro y
        apply e.injective
        apply Subtype.ext
        change (e (α (p (g*u)) y)).val = (e (α (p g) (α (p u) y))).val
        rw [hp,hp,hp,conjugatePlane_mul] }
  refine ⟨f,?_,hp⟩
  intro r
  obtain ⟨a,rfl⟩ := α.rangeRestrict_surjective r
  obtain ⟨g,hg⟩ := h.backward a
  refine ⟨g,Subtype.ext (Perm.ext (fun y => e.injective (Subtype.ext ?_)))⟩
  exact (hp g y).trans (hg y).symm

theorem range_same (α : P →* Perm Y) :
    SameAction α α.range.subtype (Equiv.refl Y) := by
  refine ⟨fun p => ⟨α.rangeRestrict p,fun _ => rfl⟩,fun r => ?_⟩
  obtain ⟨p,rfl⟩ := α.rangeRestrict_surjective r
  exact ⟨p,fun _ => rfl⟩

variable [CharZero K] [CharZero F] [CharZero L] [Infinite K] [IsAlgClosed K] [IsAlgClosure F L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype I] [IsFractionRing (ParameterRing K ι κ d) F]
  {A : I → Submodule K (Vector K d)}
  {e : ∀ i, Y ≃ projectedPoints F L (A i) M steps lower k}

theorem independent_choices (full : Full α) (small : Fintype.card κ < d)
    (apart : ∀ i j, i ≠ j → ¬ A j ≤ A i ⊔ M) (individual : ∀ i, Individual α (e i))
    (p : I → P) : ∃ g : L ≃ₐ[F] L, ∀ i y,
      (e i (α (p i) y)).val = conjugatePlane g (e i y).val := by
  choose f onto move using fun i => (individual i).image_hom
  have surj := independent_projected (full.transfer (range_same α))
    α.range.subtype_injective onto small apart e move
  obtain ⟨g,hg⟩ := surj (fun i => α.rangeRestrict (p i))
  refine ⟨g,fun i y => ?_⟩
  have eq : f i g = α.rangeRestrict (p i) := congrFun hg i
  rw [← move,eq]
  rfl

theorem choices_four {G : Fin 4 → Submodule K (Vector K d)} {u : ℕ}
    {e : ∀ i, Y ≃ projectedPoints F L (A i) (residual G) steps lower k}
    (full : Full α) (small : Fintype.card κ < d)
    (pos : Position G) (out : ∀ i, Outside G u (A i)) (distinct : Function.Injective A)
    (individual : ∀ i, Individual α (e i)) (p : I → P) :
    ∃ g : L ≃ₐ[F] L, ∀ i y, (e i (α (p i) y)).val = conjugatePlane g (e i y).val :=
  independent_choices full small
    (fun i j ne => intervals_separated pos (out i) (out j) (distinct.ne ne)) individual p

end ThreePlane.Exchange.Realize
