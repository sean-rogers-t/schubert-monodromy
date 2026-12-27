module

public import ThreeGlobal.DualTrait

/-!
# Finiteness over divisors in every rank

A common parameter family forces all points of the special fiber to
specialize from one point of the generic fiber. On the chain of stalks,
a primitive polynomial relation over the base DVR excludes any further
strict specialization in the special fiber. Finiteness follows by
Noetherianity and sobriety. Properness then gives a finite morphism over
the entire local base, with all scheme structures retained.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open IsLocalRing Polynomial

section Local

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T]

/-- If a nonunit becomes a unit under a specialization map, then every
relation vanishing at the latter point has all coefficients in the base
maximal ideal. Divide out successive powers of the variable modulo that ideal. -/
theorem coeff_mem_of_unit (i : R →+* S) (g : S →+* T) [IsLocalHom (g.comp i)]
    (a : S) (ha : ¬ IsUnit a) (hu : IsUnit (g a)) (p : R[X])
    (hp : ¬ IsUnit (g (p.eval₂ i a))) (n : ℕ) :
    p.coeff n ∈ maximalIdeal R := by
  have hconst (q : R[X]) (hq : ¬ IsUnit (g (q.eval₂ i a))) :
      ¬ IsUnit (q.coeff 0) := by
    have h : residue S (q.eval₂ i a) = 0 :=
      (residue_eq_zero_iff _).mpr fun h => hq (h.map g)
    rw [hom_eval₂, (residue_eq_zero_iff a).mpr ha, eval₂_at_zero, RingHom.comp_apply] at h
    exact fun h' => (residue_ne_zero_iff_isUnit _).mpr (h'.map i) h
  induction n generalizing p with
  | zero => exact hconst p hp
  | succ n ih =>
    have h₀ := hconst p hp
    have h : residue T (g (p.eval₂ i a)) = 0 := (residue_eq_zero_iff _).mpr hp
    have he : residue T (g (i (p.coeff 0))) = 0 :=
      (residue_eq_zero_iff _).mpr (fun h => h₀ ((isUnit_map_iff (g.comp i) _).mp h))
    rw [← X_mul_divX_add p, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, map_add, map_mul,
      map_add, map_mul, he, add_zero] at h
    rw [← coeff_divX]
    exact ih p.divX ((residue_eq_zero_iff _).mp ((hu.map (residue T)).mul_right_eq_zero.mp h))

end Local

/-- A specialization from a quasi-finite generic point over a DVR
admits no further strict specializations in the same closed fiber. -/
theorem isLocalHom_of_generic_finite {R S T U F : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [CommRing T] [CommRing U]
    [IsLocalRing S] [IsLocalRing T] [Nontrivial U] [Field F] [Algebra R F]
    [IsFractionRing R F] (i : R →+* S) (g : S →+* T) [IsLocalHom (g.comp i)]
    (h : T →+* U) (j : F →+* U) (hj : j.QuasiFinite)
    (compat : h.comp (g.comp i) = j.comp (algebraMap R F)) : IsLocalHom g := by
  let : Algebra F U := j.toAlgebra
  let : Algebra R U := (j.comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F U := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite F U := hj
  have : Module.Finite F U := .of_quasiFinite
  have : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (nonZeroDivisors R)
  have : Algebra.IsAlgebraic R U := .trans R F U
  let : NormalizedGCDMonoid R := Classical.arbitrary _
  refine ⟨fun a hu => ?_⟩
  by_contra ha
  obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := R) (h (g a))
  have hc : IsUnit (algebraMap R U p.content) := by
    apply IsUnit.map j
    rw [isUnit_iff_ne_zero, Ne, IsFractionRing.to_map_eq_zero_iff, content_eq_zero_iff]
    exact hp
  rw [p.eq_C_content_mul_primPart, map_mul, aeval_C, hc.mul_right_eq_zero, aeval_def] at he
  have hn : ¬ IsUnit (g (p.primPart.eval₂ i a)) := by
    intro u
    apply (u.map h).ne_zero
    rw [hom_eval₂, hom_eval₂, compat]
    exact he
  let m := maximalIdeal R
  have hd := (C_dvd_iff_dvd_coeff (Submodule.IsPrincipal.generator m) p.primPart).mpr
    (fun n => (Submodule.IsPrincipal.mem_iff_generator_dvd m).mp
      (coeff_mem_of_unit i g a ha hu _ hn n))
  exact (show ¬ IsUnit (Submodule.IsPrincipal.generator m) from
    Submodule.IsPrincipal.generator_mem m) (p.isPrimitive_primPart _ hd)

open AlgebraicGeometry CategoryTheory ThreePlane.Trait ThreePlane.Bridge

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {b : Y}

/-- The image of the parameter scheme contains every generalization of
every point over `b`. Properness lifts the specialization to `b` from the
generic point of the base, so the parameter scheme also dominates the base. -/
theorem parametrized_generic [IsIntegral Y] [IsProper f] [Surjective f]
    (param : Parametrized f b) :
    ∃ z : X, f z = genericPoint Y ∧ ∀ y : X, f y = b → z ⤳ y := by
  obtain ⟨D, _, _, _, j, _, _, fac⟩ := param
  let z := j (genericPoint (Spec ↧D))
  have covers (x : X) (hx : f x = b) (y : X) (h : y ⤳ x) : z ⤳ y := by
    obtain ⟨l, hl⟩ := fac x hx
    have hy : y ∈ Set.range (X.fromSpecStalk x) := by rw [Scheme.range_fromSpecStalk]; exact h
    rw [← hl] at hy
    obtain ⟨t, rfl⟩ := hy
    exact (genericPoint_specializes (l t)).map j.continuous
  refine ⟨z, ?_, fun y hy => covers y hy y (specializes_refl _)⟩
  obtain ⟨w, hw⟩ := f.surjective (genericPoint Y)
  have hwb : f w ⤳ b := by rw [hw]; exact genericPoint_specializes _
  obtain ⟨x, hwx, hx⟩ := f.isClosedMap.specializingMap hwb
  have h := (covers x hx w hwx).map f.continuous
  rw [hw] at h
  exact (h.antisymm (genericPoint_specializes _)).eq

theorem local_of_same_point {x y : Y} (h : x ⤳ y) (he : x = y) :
    IsLocalHom (Y.presheaf.stalkSpecializes h).hom := by
  subst y
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  infer_instance

theorem eq_of_local_specializes {x y : X} (h : y ⤳ x)
    (hl : IsLocalHom (X.presheaf.stalkSpecializes h).hom) : y = x := by
  have e : Spec.map (X.presheaf.stalkSpecializes h) (closedPoint (Ring y)) =
      closedPoint (Ring x) := comap_closedPoint (X.presheaf.stalkSpecializes h).hom
  have he := Scheme.fromSpecStalk_closedPoint (x := y)
  rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h] at he
  exact he.symm.trans ((congrArg (X.fromSpecStalk x) e).trans Scheme.fromSpecStalk_closedPoint)

/-- The chain `z ⤳ y ⤳ x` from a quasi-finite generic point cannot have
two distinct points over a fixed DVR stalk. -/
theorem fiber_specializes_eq [IsIntegral Y] {z y x : X} (hz : f z = genericPoint Y)
    (hq : f.QuasiFiniteAt z) (hzy : z ⤳ y) (hyx : y ⤳ x) (he : f y = f x)
    [IsDiscreteValuationRing (Ring (f x))] : y = x := by
  have hi : IsLocalHom ((X.presheaf.stalkSpecializes hyx).hom.comp (f.stalkMap x).hom) := by
    change IsLocalHom (f.stalkMap x ≫ X.presheaf.stalkSpecializes hyx).hom
    rw [← f.stalkSpecializes_stalkMap]
    have hl := local_of_same_point (hyx.map f.continuous) he
    exact RingHom.isLocalHom_comp (f.stalkMap y).hom
      (Y.presheaf.stalkSpecializes (hyx.map f.continuous)).hom
  have hj : ∀ tb : genericPoint Y ⤳ f x,
      ∃ j : Y.presheaf.stalk (genericPoint Y) ⟶ X.presheaf.stalk z, j.hom.QuasiFinite ∧
      (f.stalkMap x ≫ X.presheaf.stalkSpecializes hyx ≫ X.presheaf.stalkSpecializes hzy) =
        (Y.presheaf.stalkSpecializes tb ≫ j) := by
    rw [← hz]
    intro tb
    refine ⟨f.stalkMap z, hq, ?_⟩
    rw [TopCat.Presheaf.stalkSpecializes_comp, f.stalkSpecializes_stalkMap]
  obtain ⟨j, hj, e⟩ := hj (genericPoint_specializes _)
  exact eq_of_local_specializes hyx (isLocalHom_of_generic_finite
    (f.stalkMap x).hom (X.presheaf.stalkSpecializes hyx).hom
    (X.presheaf.stalkSpecializes hzy).hom (F := Y.functionField) j.hom hj
    (congrArg CommRingCat.Hom.hom e))

open TopologicalSpace

/-- A finite generic fiber and the common family imply a finite fiber over
a point whose local ring is a DVR. -/
theorem finite_fiber_of_parametrized [IsIntegral Y] [IsProper f] [Surjective f]
    (param : Parametrized f b) [IsDiscreteValuationRing (Ring b)]
    (hf : (f ⁻¹' {genericPoint Y}).Finite) :
    (f ⁻¹' {b}).Finite := by
  obtain ⟨z, hz, hzy⟩ := parametrized_generic param
  have hq : f.QuasiFiniteAt z := by
    have : Finite (f.fiber (f z)) := (f.fiberHomeo (f z)).finite_iff.mpr
      (by rw [hz]; exact hf)
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  have : T1Space (f.fiber b) := by
    apply t1Space_iff_specializes_imp_eq.mpr
    intro y x hyx
    let i := fun v => ((f.fiberHomeo b) v).val
    have over (t) : f (i t) = b := ((f.fiberHomeo b) t).property
    have : IsDiscreteValuationRing (Ring (f (i x))) := by rw [over]; infer_instance
    apply (f.fiberHomeo b).injective
    apply Subtype.ext
    exact fiber_specializes_eq hz hq (hzy (i y) (over _))
      (hyx.map (continuous_subtypeVal.comp (f.fiberHomeo b).continuous))
      ((over y).trans (over x).symm)
  have : IsProper (Limits.pullback.snd f (Y.fromSpecResidueField b)) := inferInstance
  have hn := LocallyOfFiniteType.isLocallyNoetherian
    (Limits.pullback.snd f (Y.fromSpecResidueField b))
  have hc := QuasiCompact.compactSpace_of_compactSpace
    (Limits.pullback.snd f (Y.fromSpecResidueField b))
  have : IsLocallyNoetherian (f.fiber b) := hn
  have : CompactSpace (f.fiber b) := hc
  have : AlgebraicGeometry.IsNoetherian (f.fiber b) := ⟨⟩
  apply (f.fiberHomeo b).finite_iff.mp
  apply Finite.of_finite_univ
  have h : (genericPoints (f.fiber b)).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  rw [← genericPoints.closure, h.isClosed.closure_eq]
  exact h

open CategoryTheory.Limits

/-- The finite neighborhood of the closed point exhausts the local base. -/
theorem finite_stalk_of_finite_preimage [IsProper f] (hf : (f ⁻¹' {b}).Finite) :
    IsFinite (pullback.snd f (Y.fromSpecStalk b)) := by
  let r := Y.fromSpecStalk b
  let u := pullback.fst f r
  let g := pullback.snd f r
  have hg : (g ⁻¹' {closedPoint (Ring b)}).Finite := by
    apply (hf.preimage u.isEmbedding.injective.injOn).subset
    intro x hx
    change (u ≫ f) x = b
    have h : u ≫ f = g ≫ r := pullback.condition
    rw [h]
    exact (congrArg r (show g x = closedPoint (Ring b) from hx)).trans
      Scheme.fromSpecStalk_closedPoint
  obtain ⟨U, hU, hfin⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton g (closedPoint (Ring b)) hg
  have htop : U = ⊤ :=
    top_le_iff.mp (fun x _ => (specializes_closedPoint x).mem_open U.isOpen hU)
  rw [htop] at hfin
  have h : IsFinite ((g ∣_ ⊤) ≫ (Spec (Y.presheaf.stalk b)).topIso.hom) := inferInstance
  rw [Scheme.topIso_hom, morphismRestrict_ι] at h
  let v := (g ⁻¹ᵁ ⊤).ι
  have : IsIso v := by
    unfold v
    rw [Scheme.Hom.preimage_top, ← Scheme.topIso_hom]
    infer_instance
  have hh : IsFinite (inv v ≫ v ≫ g) := inferInstance
  rwa [IsIso.inv_hom_id_assoc] at hh

open ThreePlane.Frame ThreePlane.Place

variable {K L ι : Type} [Field K] [CharZero K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}

/-- The whole incidence over every height-one local ring is finite. -/
theorem finite_stalk_all (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P)
    (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1) :
    IsFinite (pullback.snd (schubertMap K n m a)
      ((Spec ↧(CellRing K ι n)).fromSpecStalk b)) := by
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have inj : Function.Injective (algebraMap (CellRing K ι n) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj s.size (generic_rows K n m a) p
  apply finite_stalk_of_finite_preimage
  apply finite_fiber_of_parametrized (schubert_parametrized s p b ht)
  let j := algebraMap (CellRing K ι n) (Generic K ι n)
  have hf := finite_preimage_of_finite_lifts (schubertMap K n m a)
    (Spec.map (CommRingCat.ofHom j))
    ((fieldLifts (generic_rows K n m a) s.size).finite_iff.mpr (geometric_cell_finite K s).1)
  have he : affine_prime j = genericPoint (Spec ↧(CellRing K ι n)) := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    rw [affine_prime_ideal, (RingHom.injective_iff_ker_eq_bot j).mp inj]
    rfl
  rw [← he]
  exact hf

/-- All geometric specializations with a height-one kernel have finitely
many solution planes, without any bound on dimension or codimension. -/
theorem finite_special_all [Field L] [IsAlgClosed L] [Algebra K L]
    {x : ↥(strictIndices ι n) → L} (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (MvPolynomial.aeval (R := K) x).ker.height = 1) :
    Finite ↥(solutions (cellFrame (cellOver L x)) a m) := by
  let y := (MvPolynomial.aeval (R := K) x).toRingHom
  obtain ⟨_, _, he⟩ := affine_special y
  have hf := finite_stalk_all s p (affine_prime y) (by rw [affine_prime_ideal]; exact ht)
  have hs := specRows y (rowSpans_aeval x a m)
  rw [← he] at hs
  exact (fieldLifts hs s.size).finite_iff.mp
    ((@isFinite_pullback_iff_finite_lifts _ _ L _ _ (Ring (affine_prime y)) _
      ((Spec ↧(CellRing K ι n)).toLocallyRingedSpace.isLocalRing (affine_prime y))
      (schubertMap K n m a) _
      ((Spec ↧(CellRing K ι n)).fromSpecStalk (affine_prime y))
      (algebraMap (Ring (affine_prime y)) L) _).mp hf)

/-- In every rank the finite trait algebra is free and a normal domain. -/
theorem normal_trait_all (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P)
    (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ IsDomain S ∧
        IsIntegrallyClosed S ∧ Nonempty (Chart (schubertMap K n m a) b S) :=
  normal_trait_of_finite s p (fun _ _ _ _ _ h => finite_special_all s p h) b ht

end ThreePlane.Duality
