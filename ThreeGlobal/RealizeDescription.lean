module

public import ThreeGlobal.RealizeNormalized

/-!
# Geometric transport between different inner fibers
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

variable {q : ℕ} {A B M : Submodule E (Vector E d)} {a : ι → Fin k → ℕ}
  {z : Vector L n →ₗ[L] Vector L d} {w : ParameterRing E ι (Fin (q+n)) d →+* L}

structure Describes (w : ParameterRing E ι (Fin (q+n)) d →+* L) (A M : Submodule E (Vector E d))
    (z : Vector L n →ₗ[L] Vector L d) (e : Geo K n m a ≃ SchubertSet w A M a m) : Prop where
  presentation : ∃ x f, Chart K x f ∧ Models w A M z x ∧ ∀ P, (e P).val = (fieldImage f P.val).map z

variable {e : Geo K n m a ≃ SchubertSet w A M a m}
  {e' : Geo K n m a ≃ SchubertSet w B M a m}

theorem conjugate_sup (τ : L ≃ₐ[K] L) (P Q : Submodule L (Vector L d)) :
    conjugatePlane τ (P ⊔ Q) = conjugatePlane τ P ⊔ conjugatePlane τ Q :=
  Submodule.map_sup _ _ _

theorem Describes.transport (he : Describes w A M z e) (he' : Describes w B M z e')
    (τ : L ≃ₐ[K] L) (hτ : ∀ i, τ (entriesAt w i) = entriesAt w i)
    (hz : ∀ v, τ ∘ z v = z (τ ∘ v))
    (ha : conjugatePlane τ (planeOver (constants w) A) = planeOver (constants w) B) :
    ∃ σ, ∀ P, (e' (geometricAction K n m a σ P)).val = conjugatePlane τ (e P).val := by
  obtain ⟨x,f,hf,mx,hx⟩ := he.presentation
  obtain ⟨y,g,hg,my,hy⟩ := he'.presentation
  have hm : conjugatePlane τ (planeOver (constants w) M) = planeOver (constants w) M := by
    rw [← mx.range,LinearMap.range_eq_map,conjugate_map_of_commute τ hz]
    have top : conjugatePlane τ (⊤ : Submodule L (Vector L n)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [conjugatePlane_finrank,finrank_top]
    rw [top]
  have ht : ∀ i, τ (x i) = y i := by
    apply transport_coordinates
    intro i t le
    apply Submodule.map_injective_of_injective mx.inj
    rw [← conjugate_map_of_commute τ hz,← mx.flags i t le,← my.flags i t le]
    unfold overProjection induced interval
    rw [conjugatePlane_inf,conjugate_sup,ha,hm,conjugate_column,show τ ∘ entriesAt w =
      entriesAt w from funext hτ]
  obtain ⟨σ,hσ⟩ := transport_image hf hg τ ht
  refine ⟨σ,fun P => ?_⟩
  rw [hy,hx,conjugate_map_of_commute τ hz,hσ]
  rfl

variable {F : Type} [Field F] [Algebra F L] [Algebra E L] [Algebra K E] [IsScalarTower K E L]
  [Algebra E F] [IsScalarTower E F L]
  [Algebra (ParameterRing E ι (Fin (q+n)) d) F]
  [IsFractionRing (ParameterRing E ι (Fin (q+n)) d) F]
  [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype ι]
  {b : Vector E n →ₗ[E] Vector E d}

theorem inner_description (s : Shape a n m) (ib : Function.Injective b) (rb : b.range = M)
    (dis : Disjoint A M) (dim : Module.finrank E A + (q+n) = d)
    (hc : constants (genericMap (ParameterRing E ι (Fin (q+n)) d) F L) = algebraMap E L) :
    ∃ e : Geo K n m a ≃ InnerPoints F L q n A M a m,
      Describes (genericMap (ParameterRing E ι (Fin (q+n)) d) F L) A M (overMap L b) e ∧
      Individual (geometricAction K n m a) e ∧
      ∀ i, Disjoint (planeOver (algebraMap E L) A)
        (columnFlag (entriesAt (genericMap (ParameterRing E ι (Fin (q+n)) d) F L))
          i {j | j.val < q+n}) := by
  let r := genericMap (ParameterRing E ι (Fin (q+n)) d) F L
  have h : q+n ≤ d := by omega
  obtain ⟨g,ad⟩ := split_with h dis dim ib rb
  obtain ⟨y,hy,field,eq⟩ := unmix (basis_over g) h (parameter_free hc)
  have ad' : Adapted (planeOver (constants r) A) (planeOver (constants r) M) h
      (overEquiv L g) (overMap L b) := by rw [show constants r = algebraMap E L from hc]; exact ad.over
  have model := models_of_adapted ad' hy eq
  obtain ⟨u,inj,hu⟩ := inner_index h y
  have hi : AlgebraicIndependent K (innerCoordinates h y) :=
    (inner_free h hy).restrictScalars (algebraMap K E).injective
  obtain ⟨f,hf,hg⟩ := lift_entries hi
  obtain ⟨e,he⟩ := flag_equiv s f hf hg
  let p := e.trans (model.equiv s)
  have hp (P) : (p P).val = (fieldImage f P.val).map (overMap L b) :=
    congrArg (fun H => H.map (overMap L b)) (he P)
  have des : Describes r A M (overMap L b) p := ⟨_,_,hf,model,hp⟩
  have hz : FixedMatrix F (overMap L b) := fixed_over b
  refine ⟨p,des,⟨fun τ => ?_,fun σ => ?_⟩,fun i => ?_⟩
  · let t := (τ.restrictScalars E).restrictScalars K
    have ht := (parameter_base hc (τ.restrictScalars E)).mpr (fun z => τ.commutes z)
    exact des.transport des t ht (hz τ) (conjugate_over _ _ t (fun z => by
      rw [show constants r = algebraMap E L from hc]
      exact (τ.restrictScalars E).commutes z))
  · obtain ⟨τ,hτ,hfix⟩ := lift_over inj hy hu hf σ
    let t := AlgEquiv.ofCommutes τ.toRingEquiv (((parameter_base hc).change field τ).mp hfix)
    refine ⟨t,fun P => ?_⟩
    rw [hp,hp,hz.conjugate]
    exact congrArg (fun H => H.map (overMap L b))
      (image_conjugate f σ (τ.restrictScalars K) hτ P.val).symm
  rw [unmix_flag h hy eq i (le_refl _)]
  exact adapt_disjoint _ _ h (ad.over (L := L)).tail

end ThreePlane.Exchange.Realize
