module

public import ThreeGlobal.ExchangeBridgeField
public import ThreeGlobal.ExchangeBridgePackets

/-!
# Comparing the Schubert and free-arrow permutation actions

All flags and all solutions are transported together. The two fields
may have different absolute Galois groups, but they induce exactly the
same permutations on the corresponding fibers. The result also identifies
all ordered-pair ranks, without a positivity or primitivity assumption.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open AlgebraicGeometry CategoryTheory MvPolynomial Module
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place ThreePlane.Pair ThreePlane.Profile

variable {K L E ι : Type} [Field K] [Field L] [Field E] {n k m : ℕ} {a : ι → Fin k → ℕ}

section Embedding

variable [Algebra K E] [Algebra K L]

private theorem image_injective (f : E →ₐ[K] L) :
    Function.Injective (fieldImage (n := n) f) := by
  intro P Q he
  have h : fieldImage f (P ⊓ Q) = fieldImage f P := by rw [image_inf,he,inf_idem]
  have hp : finrank E ↥(P ⊓ Q) = finrank E P := by
    rw [← fieldImage_finrank f, h, fieldImage_finrank]
  have hq : finrank E P = finrank E Q := by
    rw [← fieldImage_finrank f, he, fieldImage_finrank]
  exact (Submodule.eq_of_le_of_finrank_eq inf_le_left hp).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (hp.trans hq))

/-- Conjugation commutes with extending the coefficients of a plane
when the two field automorphisms agree along the embedding. -/
theorem image_conjugate {F : Type} [Field F] [Algebra F E] (f : E →ₐ[K] L)
    (σ : E ≃ₐ[F] E) (τ : L ≃ₐ[K] L) (ht : ∀ z, τ (f z) = f (σ z))
    (P : Submodule E (Fin n → E)) :
    conjugatePlane τ (fieldImage f P) = fieldImage f (conjugatePlane σ P) := by
  rw [conjugatePlane_eq_fieldImage, conjugatePlane_eq_fieldImage]
  have e : τ.toAlgHom.toRingHom.comp f.toRingHom =
      f.toRingHom.comp σ.toAlgHom.toRingHom := RingHom.ext ht
  change extend τ.toAlgHom.toRingHom (extend f.toRingHom P) =
    extend f.toRingHom (extend σ.toAlgHom.toRingHom P)
  rw [← extend_comp, ← extend_comp, e]

end Embedding

section Flags

variable [Fintype ι] [Algebra K L] [IsAlgClosed L] [CharZero K]
    {x : ↥(strictIndices ι n) → L}

/-- The finite incidence adds no points under the chosen embedding of
the geometric flag field. -/
theorem flag_equiv (s : Shape a n m) (f : Generic K ι n →ₐ[K] L)
    (hf : f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
      (aeval (R := K) x).toRingHom)
    (hg : ∀ i j r, cellFrame (cellOver L x) i j r = f (geometricCell K ι n i j r)) :
    ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃
        ↥(solutions (cellFrame (cellOver L x)) a m),
      ∀ P, (e P).val = fieldImage f P.val := by
  let d : ↥(solutions (geometricCell K ι n) a m) →
      ↥(solutions (cellFrame (cellOver L x)) a m) :=
    fun P => ⟨_,solution_fieldImage f hg P.property⟩
  have ht : AtFlags (universalRows K n a m)
      (Spec.map (CommRingCat.ofHom (f.toRingHom.comp
        (algebraMap (CellRing K ι n) (Generic K ι n))))) (cellFrame (cellOver L x)) a m := by
    rw [hf]
    exact specRows _ (rowSpans_aeval x a m)
  have hd : Function.Bijective d := by
    constructor
    · intro P Q he
      exact Subtype.ext (image_injective f (congrArg Subtype.val he))
    intro Q
    obtain ⟨P,hP⟩ := descend_solution f (generic_rows K n m a) ht s.size
      (geometric_cell_finite K s).1 Q
    exact ⟨P,Subtype.ext hP⟩
  exact ⟨Equiv.ofBijective d hd,fun _ => rfl⟩

end Flags

variable [Fintype ι]

/-- A correspondence of the entire geometric fiber with the preserved
packets of prescribed rank, identifying the permutations in both directions. -/
structure PacketBridge (K : Type) [Field K] [Algebra K L] (s : Shape a n m)
    (ar : ι → Arrows n L) where
  equiv : ↥(solutions (geometricCell K ι n) a m) ≃
    {H : Packet ι n L // preserved ar H ∧ rk H = ranks (heights s) k}
  pair : ∀ P Q, rk ((equiv P).val ⊓ (equiv Q).val) = asInt (expandMarks s (profile P Q))
  center : ∀ P Q, rk ((equiv P).val ⊓ (equiv Q).val) none = (profile P Q).1
  lift : ∀ σ, ∃ τ : L ≃ₐ[K] L, (∀ t, τ (entries ar t) = entries ar t) ∧
    ∀ P v, conjugatePlane τ ((equiv P).val v) =
      (equiv (geometricAction K n m a σ P)).val v
  descend : ∀ τ : L ≃ₐ[K] L, (∀ t, τ (entries ar t) = entries ar t) →
    ∃ σ, ∀ P v, conjugatePlane τ ((equiv P).val v) =
      (equiv (geometricAction K n m a σ P)).val v

/-- The geometric action on a Schubert problem is realized, with all
pair profiles, on a free-arrow fiber over an algebraically closed field. -/
theorem packet_bridge (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (ar : ι → Arrows n L), AlgebraicIndependent K (entries ar) ∧
      Nonempty (PacketBridge K s ar) := by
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
    ⟨⟨e,eq,fun P Q => congrFun (eq P Q) none,?_,?_⟩⟩⟩
  · intro σ
    obtain ⟨τ,ht,h⟩ := hl σ
    exact ⟨τ,ht,act σ τ ht h⟩
  intro τ ht
  obtain ⟨σ,h⟩ := hd τ ht
  exact ⟨σ,act σ τ ht h⟩

end ThreePlane.Exchange
