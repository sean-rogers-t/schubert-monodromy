module

public import ThreeGlobal.ExchangeBridge

/-!
# A packet bridge preserving triple intersections at the center

Retain the common coefficient embedding when choosing the equivalence
of fibers. Intersection commutes with this embedding, including for
three arbitrary points or repeated points.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place ThreePlane.Pair ThreePlane.Profile

variable {ι : Type} [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}

/-- Choose the correspondence and the field map simultaneously. -/
theorem packet_bridge_field (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (ar : ι → Arrows n L), AlgebraicIndependent K (entries ar) ∧
      ∃ (u : PacketBridge K s ar) (f : Generic K ι n →ₐ[K] L),
      ∀ P, (u.equiv P).val none = fieldImage f P.val := by
  obtain ⟨L,_,_,_,f,x,Z,hi,ha,hf,hg,hl,hd⟩ := framed_extension K ι n
  obtain ⟨d,he⟩ := flag_equiv s f hf hg
  obtain ⟨c,hc,hq⟩ := packet_equiv s hi Z
  let e := d.trans c
  have ec (P) : (e P).val none = fieldImage f P.val := (hc (d P)).trans (he P)
  have eq (P Q) : rk ((e P).val ⊓ (e Q).val) = asInt (expandMarks s (profile P Q)) := by
    rw [show e P = c (d P) from rfl, show e Q = c (d Q) from rfl, hq,
      he, he, ordinary_image f hg]
    rfl
  have act (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) (τ : L ≃ₐ[K] L)
      (ht : ∀ t, τ (entries (arms x Z) t) = entries (arms x Z) t)
      (h : ∀ z, τ (f z) = f (σ z)) (P) :
      ∀ v, conjugatePlane τ ((e P).val v) = (e (geometricAction K n m a σ P)).val v := by
    have h1 := preserved_conjugate τ ht (e P).property.1
    have h2 := (rk_conjugate τ (e P).val).trans (e P).property.2
    let Q := geometricAction K n m a σ P
    have h3 : conjugatePlane τ ((e P).val none) = (e Q).val none := by
      rw [ec,ec]
      exact image_conjugate f σ τ h P.val
    exact congrFun (packet_ext_center s hi h1 (e Q).property.1 h2 (e Q).property.2 h3)
  refine ⟨L,inferInstance,inferInstance,inferInstance,arms x Z,ha,
    ⟨e,eq,fun P Q => congrFun (eq P Q) none,?_,?_⟩,f,ec⟩
  · intro σ
    obtain ⟨τ,ht,h⟩ := hl σ
    exact ⟨τ,ht,act σ τ ht h⟩
  intro τ ht
  obtain ⟨σ,h⟩ := hd τ ht
  exact ⟨σ,act σ τ ht h⟩

/-- The same bridge preserves all ordered triple ranks at the center. -/
theorem packet_bridge_three (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (ar : ι → Arrows n L), AlgebraicIndependent K (entries ar) ∧
      ∃ u : PacketBridge K s ar, ∀ P Q R,
        rk ((u.equiv P).val ⊓ (u.equiv Q).val ⊓ (u.equiv R).val) none =
          (finrank (Generic K ι n) ↥(P.val ⊓ Q.val ⊓ R.val) : ℤ) := by
  obtain ⟨L,_,_,_,ar,hi,u,f,hf⟩ := packet_bridge_field K s
  refine ⟨L,inferInstance,inferInstance,inferInstance,ar,hi,u,fun P Q R => ?_⟩
  rw [rk,Pi.inf_apply,Pi.inf_apply,hf,hf,hf]
  change (finrank L ↥(fieldImage f P.val ⊓ fieldImage f Q.val ⊓ fieldImage f R.val) : ℤ) = _
  rw [← image_inf,← image_inf,fieldImage_finrank]

end ThreePlane.Exchange
