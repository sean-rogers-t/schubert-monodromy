module

public import ThreePlane.MinorBorder
public import ThreePlane.SecondOrder
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# From the actual Schubert minors to a second lift

Take the matrix of the moving map from `H` to `V ⧸ P` in any fixed bases.
At exact intersection rank `j`, divisibility of its minors of size
`finrank F H - j + 1` by the cube of the parameter implies `SecondLift`.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module Polynomial

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
  {H P : Submodule F V} {A B : End F V} {j : ℕ}

/-- The matrix of `v ↦ (v + X A v + X² B v) mod P` in a basis of `H`
and a basis of the quotient by `P`. -/
def quotientJetMatrix (A B : End F V) (b : Basis J F H) (c : Basis I F (V ⧸ P)) :
    Matrix I J F[X] :=
  minorMatrix A B (fun i ↦ (c.coord i).comp P.mkQ) (fun l ↦ (b l).val)

theorem span_quotientJet_rows [Finite I] (c : Basis I F (V ⧸ P)) :
    Submodule.span F (Set.range (fun i ↦ (c.coord i).comp P.mkQ)) = P.dualAnnihilator := by
  classical
  have heq : (fun i ↦ (c.coord i).comp P.mkQ) = P.mkQ.dualMap ∘ c.dualBasis := by
    rw [Basis.coe_dualBasis]
    rfl
  rw [heq, Set.range_comp, ← Submodule.map_span, c.dualBasis.span_eq,
    Submodule.map_top, LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.ker_mkQ]

theorem span_quotientJet_cols (b : Basis J F H) :
    Submodule.span F (Set.range fun l ↦ (b l).val) = H := by
  change Submodule.span F (Set.range (H.subtype ∘ b)) = H
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The divisibility test is precisely vanishing of the minors of the
matrix over the truncated polynomial ring. -/
theorem minorsModCube_iff_zero {n : ℕ} {M : Matrix I J F[X]} :
    MinorsModCube n M ↔ ∀ (r : Fin n ↪ I) (s : Fin n ↪ J),
      ((M.map (Ideal.Quotient.mk (Ideal.span ({(X : F[X]) ^ 3} : Set F[X])))).submatrix r s).det =
        0 := by
  unfold MinorsModCube
  apply forall_congr'
  intro r
  apply forall_congr'
  intro s
  rw [← Ideal.Quotient.eq_zero_iff_dvd, RingHom.map_det_submatrix]

/-- The rank condition is independent of the chosen bases. -/
theorem MinorsModCube.changeBasis {I' J' : Type*} [Finite I] {n : ℕ}
    {b : Basis J F H} {c : Basis I F (V ⧸ P)}
    (hm : MinorsModCube n (quotientJetMatrix A B b c))
    (b' : Basis J' F H) (c' : Basis I' F (V ⧸ P)) :
    MinorsModCube n (quotientJetMatrix A B b' c') := by
  intro r s
  unfold quotientJetMatrix at hm
  refine hm.of_spans (fun i ↦ (c'.coord (r i)).comp P.mkQ)
    (fun l ↦ (b' (s l)).val) ?_ ?_
  · rw [span_quotientJet_rows c]
    intro i
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    have hz : P.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
    rw [LinearMap.comp_apply, hz, map_zero]
  · rw [span_quotientJet_cols b]
    exact fun l ↦ (b' (s l)).property

variable [FiniteDimensional F V]

/-- The Schubert rank constraint through degree two in fixed coordinates. -/
def SchubertMinors (H P : Submodule F V) (j : ℕ) (A B : End F V) : Prop :=
  MinorsModCube (finrank F H - j + 1)
    (quotientJetMatrix A B (finBasis F H) (finBasis F (V ⧸ P)))

theorem schubertMinors_iff_basis [Finite I] (b : Basis J F H) (c : Basis I F (V ⧸ P)) :
    SchubertMinors H P j A B ↔
      MinorsModCube (finrank F H - j + 1) (quotientJetMatrix A B b c) :=
  ⟨fun h ↦ MinorsModCube.changeBasis h b c,
    fun h ↦ h.changeBasis (finBasis F H) (finBasis F (V ⧸ P))⟩


/-- Rank of the unperturbed projection from `H` to the quotient by `P`. -/
theorem finrank_image_mkQ (H P : Submodule F V) :
    finrank F (H.map P.mkQ) = finrank F H - finrank F (H ⊓ P : Submodule F V) := by
  have h := (P.mkQ.comp H.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    (Submodule.equivSubtypeMap H (P.comap H.subtype)).finrank_eq, Submodule.map_comap_subtype] at h
  omega

/-- Lift an image basis and extend its coordinate forms across the ambient
quotient. This gives an identity pivot of the full unperturbed rank. -/
theorem exists_minor_pivot (H P : Submodule F V) {r : ℕ}
    (hr : finrank F (H.map P.mkQ) = r) :
    ∃ (u : Fin r → V) (ψ : Fin r → Dual F V), (∀ i, u i ∈ H) ∧
      (∀ i, ψ i ∈ P.dualAnnihilator) ∧ (∀ i l, ψ i (u l) = if i = l then 1 else 0) := by
  let S := H.map P.mkQ
  let b := finBasisOfFinrankEq F S hr
  have hu₀ (i : Fin r) : ∃ x ∈ H, P.mkQ x = (b i).val := Submodule.mem_map.mp (b i).property
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice hu₀
  obtain ⟨ψ, hψ⟩ := Classical.axiomOfChoice fun i ↦ (b.coord i).exists_extend
  refine ⟨u, fun i ↦ (ψ i).comp P.mkQ, fun i ↦ (hu i).1, ?_, ?_⟩
  · intro i
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    have hz : P.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
    rw [LinearMap.comp_apply, hz, map_zero]
  · intro i l
    rw [LinearMap.comp_apply, (hu l).2]
    change (ψ i).comp S.subtype (b l) = _
    rw [hψ i, Basis.coord_apply, Basis.repr_self_apply]
    simp [eq_comm]

/-- The vanishing minors give a second-order compatibility condition for
any first-order correction, before choosing such a correction. -/
theorem pair_mem_sup_of_minors {φ : I → Dual F V} {x : J → V}
    (hφ : Submodule.span F (Set.range φ) = P.dualAnnihilator)
    (hx : Submodule.span F (Set.range x) = H)
    (hexact : finrank F (H ⊓ P : Submodule F V) = j)
    (hm : MinorsModCube (finrank F H - j + 1) (minorMatrix A B φ x))
    {v w : V} (hv : v ∈ H ⊓ P) (hw : w ∈ H) (hlin : A v + w ∈ P) :
    B v + A w ∈ H ⊔ P := by
  let r := finrank F H - j
  have hr : finrank F (H.map P.mkQ) = r := by rw [finrank_image_mkQ, hexact]
  obtain ⟨u, ψ, hu, hψ, hpivot⟩ := exists_minor_pivot H P hr
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro ℓ hℓ
  let ρ : Fin (r + 1) → Dual F V := Fin.cons ℓ ψ
  have hρ (i : Fin (r + 1)) : ρ i ∈ P.dualAnnihilator := by
    cases i using Fin.cases with
    | zero => exact Submodule.dualAnnihilator_anti le_sup_right hℓ
    | succ a => exact hψ a
  have hdet (y : V) (hy : y ∈ H) :
      X ^ 3 ∣ (minorMatrix A B ρ (Fin.cons y u)).det := by
    refine hm.of_spans ρ (Fin.cons y u) ?_ ?_
    · rw [hφ]
      exact hρ
    · rw [hx]
      intro i
      cases i using Fin.cases with
      | zero => exact hy
      | succ a => exact hu a
  have hzero (i : Fin r) : ρ 0 (u i) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hℓ _ ((le_sup_left : H ≤ H ⊔ P) (hu i))
  have hone (i l : Fin r) : ρ i.succ (u l) = if i = l then 1 else 0 := hpivot i l
  exact minor_border_pair hzero hone
    (fun i ↦ (Submodule.mem_dualAnnihilator _).mp (hρ i) _ hv.2)
    (fun i ↦ (Submodule.mem_dualAnnihilator _).mp (hρ i) _ hlin)
    (hdet v hv.1) (hdet w hw)

/-- First test the pair `(0,v)` to obtain the linear correction, then test
`(v,w)` to obtain the required quadratic correction modulo `H + P`. -/
theorem secondLift_of_spanning_minors {φ : I → Dual F V} {x : J → V}
    (hφ : Submodule.span F (Set.range φ) = P.dualAnnihilator)
    (hx : Submodule.span F (Set.range x) = H)
    (hexact : finrank F (H ⊓ P : Submodule F V) = j)
    (hm : MinorsModCube (finrank F H - j + 1) (minorMatrix A B φ x)) :
    SecondLift H P A B := by
  intro v hv
  have hfirst := pair_mem_sup_of_minors hφ hx hexact hm (v := 0) (Submodule.zero_mem _) hv.1
    (by rw [map_zero, zero_add]; exact hv.2)
  rw [map_zero, zero_add] at hfirst
  obtain ⟨y, hy, z, hz, heq⟩ := Submodule.mem_sup.mp hfirst
  have hlin : A v + -y ∈ P := by
    rw [← heq, add_comm y, add_assoc, add_neg_cancel, add_zero]
    exact hz
  exact ⟨-y, H.neg_mem hy, hlin, pair_mem_sup_of_minors hφ hx hexact hm hv (H.neg_mem hy) hlin⟩

/-- At an exact-rank Schubert step, the ordinary minors of the quotient
matrix modulo the cube of the parameter give the coefficient lifting
equations. The bases need no adaptation to the kernel or image. -/
theorem secondLift_of_minors_mod_cube [Finite I] (b : Basis J F H) (c : Basis I F (V ⧸ P))
    (hexact : finrank F (H ⊓ P : Submodule F V) = j)
    (hm : MinorsModCube (finrank F H - j + 1) (quotientJetMatrix A B b c)) :
    SecondLift H P A B :=
  secondLift_of_spanning_minors (span_quotientJet_rows c) (span_quotientJet_cols b) hexact hm

/-- At exact rank the Schubert minors imply a lift for every kernel vector. -/
theorem SchubertMinors.secondLift (hm : SchubertMinors H P j A B)
    (hexact : finrank F (H ⊓ P : Submodule F V) = j) : SecondLift H P A B :=
  secondLift_of_minors_mod_cube (finBasis F H) (finBasis F (V ⧸ P)) hexact hm

omit [FiniteDimensional F V] in
/-- The first-order rank condition is already a consequence of a second lift. -/
theorem SecondLift.first_order (hl : SecondLift H P A B) :
    ∀ v ∈ H ⊓ P, A v ∈ H ⊔ P := by
  intro v hv
  obtain ⟨w, hw, hw', _⟩ := hl v hv
  exact Submodule.mem_sup.mpr ⟨-w, H.neg_mem hw, A v + w, hw', by abel⟩

end ThreePlane
