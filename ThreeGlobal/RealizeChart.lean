module

public import ThreeGlobal.RealizeLiftCell

/-!
# The action of a subtuple of independent cell coordinates
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place ThreePlane.Profile MvPolynomial

variable {K L F ι J I : Type} [Field K] [Field L] [Field F] [Algebra K L]
  [IsAlgClosed L] [CharZero K] [IsAlgClosed K] [Finite J] [Fintype ι]
  {n k m : ℕ} {x : ↥(strictIndices ι n) → L} {y : J → L}

omit [IsAlgClosed L] [CharZero K] [IsAlgClosed K] [Finite J] in
theorem split_entries (hi : AlgebraicIndependent K y) {u : I → J} (inj : Function.Injective u) :
    AlgebraicIndependent K (Sum.elim (y ∘ u) (y ∘ (Subtype.val : ↥(Set.range u)ᶜ → J))) := by
  let c := Sum.elim u (Subtype.val : ↥(Set.range u)ᶜ → J)
  have hc : Function.Injective c := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (inj he)
    · exact (b.property ⟨a,he⟩).elim
    · exact (a.property ⟨b,he.symm⟩).elim
    exact congrArg Sum.inr (Subtype.ext he)
  have eq : y ∘ c = Sum.elim (y ∘ u) (y ∘ (Subtype.val : ↥(Set.range u)ᶜ → J)) := by
    funext a
    cases a <;> rfl
  rw [← eq]
  exact hi.comp c hc

theorem subtuple_lift {u : ↥(strictIndices ι n) → J} (inj : Function.Injective u)
    (hi : AlgebraicIndependent K y) (eq : x = y ∘ u) {f : Generic K ι n →ₐ[K] L}
    (hf : f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
      (aeval (R := K) x).toRingHom) (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) :
    ∃ τ : L ≃ₐ[K] L, (∀ z, τ (f z) = f (σ z)) ∧ ∀ j, τ (y j) = y j := by
  subst x
  obtain ⟨τ,hτ,hx,hz⟩ := lift_cell (split_entries hi inj) hf σ
  refine ⟨τ,hτ,fun j => ?_⟩
  by_cases hj : j ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hj
    exact hx i
  let z := y ∘ (Subtype.val : ↥(Set.range u)ᶜ → J)
  let R := Algebra.adjoin K (Set.range z)
  let p : R := ⟨y j,Algebra.subset_adjoin ⟨⟨j,hj⟩,rfl⟩⟩
  exact hz _ (isAlgebraic_algebraMap (A := L) p)

variable [Algebra K F] [Algebra F L] [IsScalarTower K F L]

def DefinesBase (K F : Type) [Field K] [Field F] [Algebra K L] [Algebra F L] (y : J → L) :=
  ∀ τ : L ≃ₐ[K] L, (∀ j, τ (y j) = y j) ↔ ∀ b, τ (algebraMap F L b) = algebraMap F L b

abbrev CellPoints (x : ↥(strictIndices ι n) → L) (a : ι → Fin k → ℕ) (m : ℕ) :=
  ↥(solutions (cellFrame (cellOver L x)) a m)

abbrev Geo (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  ↥(solutions (geometricCell K ι n) a m)

theorem subtuple_action {a : ι → Fin k → ℕ} (s : Shape a n m)
    {u : ↥(strictIndices ι n) → J} (inj : Function.Injective u) (hi : AlgebraicIndependent K y)
    (eq : x = y ∘ u) (base : DefinesBase K F y) :
    ∃ e : Geo K n m a ≃ CellPoints x a m,
      (∀ τ : L ≃ₐ[F] L, ∃ σ, ∀ P,
        (e (geometricAction K n m a σ P)).val = conjugatePlane τ (e P).val) ∧
      ∀ σ, ∃ τ : L ≃ₐ[F] L, ∀ P,
        (e (geometricAction K n m a σ P)).val = conjugatePlane τ (e P).val := by
  have hx : AlgebraicIndependent K x := eq.symm ▸ hi.comp u inj
  obtain ⟨f,hf,hg⟩ := lift_entries hx
  obtain ⟨e,he⟩ := flag_equiv s f hf hg
  refine ⟨e,fun τ => ?_,fun σ => ?_⟩
  · let t := τ.restrictScalars K
    have ht := (base t).mpr (fun b => τ.commutes b)
    obtain ⟨σ,hσ⟩ := descend_coordinates f x hf t (fun i => by rw [eq]; exact ht (u i))
    refine ⟨σ,fun P => ?_⟩
    rw [he,he]
    exact (image_conjugate f σ t hσ P.val).symm
  obtain ⟨τ,hτ,hfix⟩ := subtuple_lift inj hi eq hf σ
  refine ⟨AlgEquiv.ofCommutes τ.toRingEquiv ((base τ).mp hfix),fun P => ?_⟩
  rw [he,he]
  exact (image_conjugate f σ τ hτ P.val).symm

end ThreePlane.Exchange.Realize
