module

public import ThreeGlobal.Absolute
public import ThreeGlobal.LocalTest

/-!
# A local derivative test from separation of reductions

The two coordinates of a weighted trace record the derivative and
the value. Multiplying the input by a squared difference kills both
coordinates at an unwanted conjugate, including the Leibniz term.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

variable {K R F E Ω I : Type} [Field K] [CommRing R] [Field F] [Field E] [Field Ω]
  [Algebra K E] [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
  [Algebra R Ω] [Fintype I]

private theorem eliminate (D : Derivation K E E) (M : IntermediateField F E)
    (ψ : integralClosure R E →ₐ[R] Ω) (σ : I → E ≃ₐ[F] E) (e : I)
    (id : ∀ y ∈ M, σ e y = y)
    (detect : ∀ i, i ≠ e → ∃ x : integralClosure R E, (x : E) ∈ M ∧
      ψ (onIntegral (σ i) x) ≠ ψ x)
    (trace : ∀ y : E, y ∈ M → IsIntegral R y → IsIntegral R (D (∑ i, σ i y)))
    (z : E) (hz : z ∈ M) (hi : IsIntegral R z) :
    ∃ a : integralClosure R E, ψ a ≠ 0 ∧ IsIntegral R ((a : E) * D z) := by
  classical
  let U (a : I → integralClosure R E) (b : I → E) (y : E) :=
    ∑ i, ((a i : E) * D (σ i y) + b i * σ i y)
  have step (T : Finset I) (he : e ∉ T) :
      ∃ (a : I → integralClosure R E) (b : I → E), ψ (a e) ≠ 0 ∧
        (∀ i ∈ T, a i = 0 ∧ b i = 0) ∧
        ∀ y : E, y ∈ M → IsIntegral R y → IsIntegral R (U a b y) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,fun _ => 0,by simp,by simp,fun y hy int => ?_⟩
      simpa [U,map_sum] using trace y hy int
    | @insert j T _ ih =>
      obtain ⟨a,b,ne,old,good⟩ := ih (fun h => he (Finset.mem_insert_of_mem h))
      obtain ⟨x,mem,sep⟩ := detect j (by rintro rfl; exact he (Finset.mem_insert_self _ _))
      let q := onIntegral (σ j) x
      let c i := onIntegral (σ i) x - q
      let a' i := a i * c i ^ 2
      let b' i := b i * (c i : E) ^ 2 + 2 * (a i : E) * (c i : E) * D (σ i x)
      refine ⟨a',b',?_,?_,?_⟩
      · have eq : onIntegral (σ e) x = x := Subtype.ext (id _ mem)
        rw [show a' e = a e * c e ^ 2 from rfl, map_mul, map_pow]
        apply mul_ne_zero ne
        apply pow_ne_zero
        unfold c q
        rw [map_sub,eq]
        exact sub_ne_zero.mpr (Ne.symm sep)
      · intro i hiT
        rcases Finset.mem_insert.mp hiT with rfl | h
        · simp [a',b',c,q]
        · obtain ⟨ha,hb⟩ := old i h
          simp [a',b',ha,hb]
      · intro y hy iy
        have ix : IsIntegral R (x : E) := x.property
        have iq : IsIntegral R (q : E) := q.property
        have mid := good (x * y) (M.mul_mem mem hy) (ix.mul iy)
        have top := good (x * (x * y)) (M.mul_mem mem (M.mul_mem mem hy)) (ix.mul (ix.mul iy))
        have eq : U a' b' y =
            (U a b (x * (x * y)) - q * U a b (x * y)) -
              q * (U a b (x * y) - q * U a b y) := by
          unfold U
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [a',b',c,Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_sub,
            coe_onIntegral,map_mul,Derivation.leibniz,smul_eq_mul]
          ring
        rw [eq]
        exact (top.sub (iq.mul mid)).sub (iq.mul (mid.sub (iq.mul (good y hy iy))))
  obtain ⟨a,b,ne,kill,good⟩ := step (Finset.univ.erase e) (Finset.notMem_erase _ _)
  have formula (y : E) (hy : y ∈ M) : U a b y = (a e : E) * D y + b e * y := by
    unfold U
    rw [Finset.sum_eq_single e]
    · rw [id y hy]
    · intro i hi h
      obtain ⟨ha,hb⟩ := kill i (Finset.mem_erase.mpr ⟨h,hi⟩)
      simp [ha,hb]
    · simp
  have h1 := good 1 M.one_mem isIntegral_one
  have h2 := good z hz hi
  rw [formula 1 M.one_mem] at h1
  rw [formula z hz] at h2
  have hb : IsIntegral R (b e) := by simpa using h1
  exact ⟨a e, ne, by simpa using h2.sub (hb.mul hi)⟩

variable [IsIntegrallyClosed R] [IsFractionRing R F]
  [IsGalois F E] [CharZero Ω]

/-- At a fixed reduction, inertia-fixity of z gives a denominator
for Dz that survives this reduction. It suffices that D carry R into
elements integral over R. -/
theorem derivative_denominator (D : Derivation K E E)
    (preserves : ∀ r : R, IsIntegral R (D (algebraMap R E r)))
    (ψ : integralClosure R E →ₐ[R] Ω) (z : E) (hz : IsIntegral R z)
    (fixed : ∀ σ : E ≃ₐ[F] E, Inertial ψ σ → σ z = z) :
    ∃ a : integralClosure R E, ψ a ≠ 0 ∧ IsIntegral R ((a : E) * D z) := by
  classical
  let M := IntermediateField.adjoin F ({z} : Set E)
  have : FiniteDimensional F M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  let J := M →ₐ[F] E
  let := Fintype.ofFinite J
  let σ (i : J) := AlgEquiv.ofBijective (i.liftNormal E) (AlgHom.normal_bijective F E E _)
  have acts (i : J) (y : M) : σ i y = i y := i.liftNormal_commutes E y
  have id (y : E) (hy : y ∈ M) : σ M.val y = y := acts M.val ⟨y,hy⟩
  have detect (i : J) (hi : i ≠ M.val) :
      ∃ x : integralClosure R E, (x : E) ∈ M ∧ ψ (onIntegral (σ i) x) ≠ ψ x := by
    apply (fixed_iff_separation ψ z).mp fixed
    intro he
    apply hi
    apply IntermediateField.adjoin_algHom_ext F
    intro v hv
    have ev : v = z := hv
    subst v
    exact (acts i ⟨z,IntermediateField.subset_adjoin F _ rfl⟩).symm.trans he
  have trace (y : E) (hy : y ∈ M) (iy : IsIntegral R y) :
      IsIntegral R (D (∑ i : J, σ i y)) := by
    have int : IsIntegral R (∑ i : J, σ i y) :=
      IsIntegral.sum _ (fun i _ => iy.map ((σ i).restrictScalars R))
    have mem : (∑ i : J, σ i y) ∈ Set.range (algebraMap F E) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro τ
      rw [map_sum]
      let p : Equiv.Perm J := AlgEquiv.arrowCongr (AlgEquiv.refl : M ≃ₐ[F] M) τ
      refine Eq.trans ?_ (Equiv.sum_comp p (fun i => σ i y))
      apply Finset.sum_congr rfl
      intro i _
      exact (congrArg τ (acts i ⟨y,hy⟩)).trans (acts (p i) ⟨y,hy⟩).symm
    obtain ⟨c,hc⟩ := mem
    rw [← hc] at int ⊢
    obtain ⟨r,hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (isIntegral_algebraMap_iff.mp int)
    rw [← hr, ← IsScalarTower.algebraMap_apply]
    exact preserves r
  exact eliminate D M ψ σ M.val id detect trace z (IntermediateField.subset_adjoin F _ rfl) hz

/-- Derivation stability at a local normal base. There need not be a
common choice of denominator for the different prolongations. -/
theorem local_integral_derivative [IsLocalRing R] [CharZero K]
    (v : K →+* R) (D : Derivation K E E)
    (preserves : ∀ r : R, IsIntegral R (D (algebraMap R E r)))
    (z : E) (hz : IsIntegral R z)
    (fixed : ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] [Algebra R L]
      [IsLocalHom (algebraMap R L)] (ψ : integralClosure R E →ₐ[R] L)
      (σ : E ≃ₐ[F] E), Inertial ψ σ → σ z = z) : IsIntegral R (D z) := by
  apply integral_of_local_denominators v
  intro L _ _ _ _ _ ψ
  exact derivative_denominator D preserves ψ z hz (fixed L ψ)

end ThreePlane.Place
