module

public import ThreeGlobal.RealizeIndependent

/-!
# Transport between coordinate fields at two projected flags
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Pair ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

abbrev GalCell (K ι : Type) [Field K] (n : ℕ) :=
  Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n

abbrev Chart (K : Type) [Field K] [Algebra K L] (x : ↥(strictIndices ι n) → L)
    (f : Generic K ι n →ₐ[K] L) :=
  f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
    (aeval (R := K) x).toRingHom

variable {x y : ↥(strictIndices ι n) → L} {f g : Generic K ι n →ₐ[K] L}

theorem descend_between (hf : Chart K x f) (hg : Chart K y g)
    (τ : L ≃ₐ[K] L) (ht : ∀ i, τ (x i) = y i) :
    ∃ σ : GalCell K ι n, ∀ z, τ (f z) = g (σ z) := by
  let R := CellRing K ι n
  let F := CellField K ι n
  let E := Generic K ι n
  have hp : τ.toAlgHom.comp (aeval (R := K) x) = aeval (R := K) y := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    exact ht i
  have hr (p : R) : τ (f (algebraMap F E (algebraMap R F p))) =
      g (algebraMap F E (algebraMap R F p)) := by
    rw [← IsScalarTower.algebraMap_apply]
    have he : f (algebraMap R E p) = aeval (R := K) x p := DFunLike.congr_fun hf p
    have he' : g (algebraMap R E p) = aeval (R := K) y p := DFunLike.congr_fun hg p
    rw [he,he']
    exact DFunLike.congr_fun hp p
  let : Algebra E L := g.toRingHom.toAlgebra
  let : Algebra F L := (g.toRingHom.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
  let u : E →ₐ[F] L :=
    { τ.toRingEquiv.toRingHom.comp f.toRingHom with
      commutes' := fun w => by
        obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R w
        change τ (f (algebraMap F E _)) = g (algebraMap F E _)
        rw [map_div₀,map_div₀,map_div₀,map_div₀,hr,hr] }
  refine ⟨u.restrictNormal' E,fun z => ?_⟩
  have e := (u.restrictNormal_commutes E z).symm
  rw [Algebra.algebraMap_self_apply] at e
  exact e

theorem transport_image (hf : Chart K x f) (hg : Chart K y g)
    (τ : L ≃ₐ[K] L) (ht : ∀ i, τ (x i) = y i) :
    ∃ σ : GalCell K ι n, ∀ P : Submodule (Generic K ι n) (Fin n → Generic K ι n),
      conjugatePlane τ (fieldImage f P) = fieldImage g (conjugatePlane σ P) := by
  obtain ⟨σ,hσ⟩ := descend_between hf hg τ ht
  refine ⟨σ,fun P => ?_⟩
  rw [conjugatePlane_eq_fieldImage, conjugatePlane_eq_fieldImage]
  have e : τ.toAlgHom.toRingHom.comp f.toRingHom =
      g.toRingHom.comp σ.toAlgHom.toRingHom := RingHom.ext hσ
  change extend τ.toAlgHom.toRingHom (extend f.toRingHom P) =
    extend g.toRingHom (extend σ.toAlgHom.toRingHom P)
  rw [← extend_comp,← extend_comp,e]

omit [Algebra K L] in
theorem lower_mem (a : Values L ι (Fin n) n) (i : ι) (j : Fin n) :
    lower a i j ∈ flag (cellFrame a i) (j.val + 1) := by
  rw [flag,step,cellFrame,basisOfColumns_coe]
  exact Submodule.subset_span ⟨j,Nat.lt_succ_self _,rfl⟩

theorem transport_coordinates (τ : L ≃ₐ[K] L)
    (ht : ∀ i t, t ≤ n → conjugatePlane τ (flag (cellFrame (cellOver L x) i) t) =
      flag (cellFrame (cellOver L y) i) t) : ∀ u, τ (x u) = y u := by
  rintro ⟨⟨i,j,r⟩,hr⟩
  let a := cellOver L x
  let b := cellOver L y
  have hm : τ ∘ lower a i j ∈ flag (cellFrame b i) (j.val+1) := by
    rw [← ht _ _ j.isLt]
    exact ⟨_,lower_mem a i j,rfl⟩
  have zero := cell_prefix_zero b i j.isLt
    (Submodule.sub_mem _ hm (lower_mem b i j)) (fun v hv => by
      have h : ¬j < v := by omega
      simp [lower,h,apply_ite τ])
  have e := congrFun (sub_eq_zero.mp zero) r
  have lt : j < r := hr
  change τ (lower (cellOver L x) i j r) = lower (cellOver L y) i j r at e
  simpa [lower,lt,cellOver] using e

end ThreePlane.Exchange.Realize
