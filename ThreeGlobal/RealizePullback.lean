module

public import ThreeGlobal.RealizeArtin

/-!
# Individual fields suffice for independence

The input for each coordinate is any faithful field action inside
the common ambient field. Its fixed elements must arise from rational
functions of that coordinate's interval flags.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath

variable {K F L G P Ω I ι κ : Type} [Field K] [Field F] [Field L] [Algebra F L]
  [Group G] [Group P] {u : G →* (L ≃ₐ[F] L)} {f : G →* P} {H : F → Prop}

/-- A model for a single coordinate. The predicate H records the
origin of the fixed field. -/
def Pullback (u : G →* (L ≃ₐ[F] L)) (f : G →* P) (H : F → Prop) : Prop :=
  ∃ E : Type, ∃ (_ : Field E) (m : E →+* L) (v : P →* (E ≃+* E)),
    Function.Injective v ∧ (∀ g z, u g (m z) = m (v (f g) z)) ∧
    ∀ z, (∀ p, v p z = z) → ∃ x : F, algebraMap F L x = m z ∧ H x

theorem Pullback.mono {R : F → Prop} (h : Pullback u f H)
    (le : ∀ x, H x → R x) : Pullback u f R := by
  obtain ⟨E,fld,m,v,faith,eq,fixed⟩ := h
  refine ⟨E,fld,m,v,faith,eq,fun z hz => ?_⟩
  obtain ⟨x,hx,ok⟩ := fixed z hz
  exact ⟨x,hx,le x ok⟩

theorem Pullback.radical [Finite P] (h : Pullback u f H) (χ : P →* ℤˣ) :
    ∃ x, Radical u f χ x ∧ H x := by
  obtain ⟨E,fld,m,v,faith,eq,fixed⟩ := h
  obtain ⟨z,nz,move,sq⟩ := artin_sign v faith χ
  obtain ⟨x,hx,ok⟩ := fixed _ sq
  refine ⟨x,⟨m z,(map_ne_zero m).mpr nz,by rw [hx,map_pow],fun g => ?_⟩,ok⟩
  rw [eq,move,map_mul,map_sign]

variable [CharZero L] [Infinite K] [IsAlgClosed K] [Fintype I] [Fintype ι]
  [DecidableEq ι] [Fintype κ] {d : ℕ} [Algebra (ParameterRing K ι κ d) F]
  [IsFractionRing (ParameterRing K ι κ d) F]
  {f : I → G →* P} {α : P →* Perm Ω} {A S : I → ι → Submodule K (Vector K d)}

theorem independent_of_pullbacks (full : Full α) (faith : Function.Injective α)
    (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ z, (∀ g, u g z = z) → ∃ a, algebraMap F L a = z)
    (small : Fintype.card κ < d) (apart : ∀ i j, i ≠ j → ∀ k, ¬ A j k ≤ S i k)
    (model : ∀ i, Pullback u (f i) (InvariantFraction κ (A i) (S i))) :
    Function.Surjective (tuple f) := by
  have : Finite Ω := full.finite
  have : Finite P := Finite.of_injective α faith
  exact independent_product full faith onto base small apart (fun i => (model i).radical)

end ThreePlane.Exchange.Realize
