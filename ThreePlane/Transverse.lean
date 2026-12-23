module

public import ThreePlane.Critical

/-!
# A numerical bound from a single transverse configuration

If a nonzero vector lies in all selected intersections, arbitrary independent
motions at that vector must lift modulo H + Pᵢ. A quotient dimension count
then controls the sum of the codimensions in H. The reference configuration
and the configuration using the bound can live over different fields.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {H : Submodule F V} {P : ι → Submodule F V} {U : ι → J → Submodule F V}

/-- Every tuple of selected-step motions admits a common solution motion. -/
def StepTransverse (H : Submodule F V) (P : ι → Submodule F V) : Prop :=
  ∀ Y : ι → End F V, ∃ X : End F V, ∀ i, ∀ v ∈ H ⊓ P i, (X - Y i) v ∈ H ⊔ P i

/-- Surjectivity of the projection of the full joint tangent space onto the
input motions. Each input has a single motion for all of its flag steps. -/
def JointTransverse (H : Submodule F V) (U : ι → J → Submodule F V) : Prop :=
  ∀ Y : ι → End F V, ∃ X : End F V, (X, Y) ∈ joint H U

theorem jointTransverse_iff_map_top :
    JointTransverse H U ↔
      (joint H U).map (LinearMap.snd F (End F V) (ι → End F V)) = ⊤ := by
  rw [← LinearMap.range_domRestrict, LinearMap.range_eq_top]
  constructor
  · intro h Y
    obtain ⟨X, hX⟩ := h Y
    exact ⟨⟨(X, Y), hX⟩, rfl⟩
  · intro h Y
    obtain ⟨⟨⟨X, Z⟩, hp⟩, hZ⟩ := h Y
    change Z = Y at hZ
    exact ⟨X, hZ ▸ hp⟩

/-- Select one step per input, padding inactive inputs by the full space. -/
theorem JointTransverse.selected (h : JointTransverse H U)
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j) : StepTransverse H P := by
  intro Y
  obtain ⟨X, hX⟩ := h Y
  refine ⟨X, fun i => ?_⟩
  rcases sel i with hi | ⟨j, hi⟩
  · simp [hi]
  · rw [hi]
    exact hX i j

/-- For a nonzero common vector one can specify arbitrary residues modulo
H + Pᵢ. Evaluate the lifting equation at that vector. -/
theorem StepTransverse.quotient_surjective (h : StepTransverse H P)
    {e : V} (he : e ≠ 0) (heH : e ∈ H) (heP : ∀ i, e ∈ P i) :
    Function.Surjective (LinearMap.pi fun i => (H ⊔ P i : Submodule F V).mkQ) := by
  intro z
  choose w hw using fun i => (H ⊔ P i : Submodule F V).mkQ_surjective (z i)
  obtain ⟨α, ha, _⟩ := separator (U := (⊥ : Submodule F V)) (x := e) (by simpa using he)
  obtain ⟨X, hX⟩ := h (fun i => α.smulRight (w i))
  refine ⟨X e, funext fun i => ?_⟩
  rw [← hw i]
  apply (Submodule.Quotient.eq _).mpr
  simpa [ha] using hX i e ⟨heH, heP i⟩

variable [FiniteDimensional F V]

/-- Codimension of P splits into the missing dimensions in H and in V/H. -/
theorem selected_codim (H P : Submodule F V) :
    finrank F (V ⧸ P) =
      finrank F (H.map P.mkQ) + finrank F (V ⧸ (H ⊔ P : Submodule F V)) := by
  have a := residue_rank H P
  have b := P.finrank_quotient_add_finrank
  have c := (H ⊔ P : Submodule F V).finrank_quotient_add_finrank
  have d := Submodule.finrank_sup_add_finrank_inf_eq H P
  omega

variable [Fintype ι]

/-- In a square problem of expected tangent dimension, a solution without a
nonzero Grassmannian tangent supplies the required transverse reference. -/
theorem jointTransverse_iff_not_critical (ht : Expected H U) :
    JointTransverse H U ↔ ¬ Critical H U := by
  rw [jointTransverse_iff_map_top]
  constructor
  · intro h hc
    have hl := hc.image_lt ht
    unfold flagImage at hl
    rw [h, finrank_top] at hl
    exact lt_irrefl _ hl
  · intro hn
    have hv : vertical (joint H U) ≤ (action H).ker := by
      intro X hx
      exact LinearMap.mem_ker.mpr (by
        by_contra hne
        exact hn ⟨X, hx, hne⟩)
    have hdim := Submodule.finrank_mono hv
    have hp := projection_rank (joint H U)
    unfold Expected at ht
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top]
    omega

omit [FiniteDimensional F V] in
/-- The same evaluation obstruction in dual form. A transverse configuration
cannot support a nontrivial common-line conormal relation. -/
theorem StepTransverse.no_line (h : StepTransverse H P)
    {e : V} {φ : ι → Dual F V} (d : LineData H P e φ) : False := by
  obtain ⟨w, hw⟩ := d.witness
  obtain ⟨x, hx⟩ := h.quotient_surjective d.nz d.inH d.inP
    (fun i => (H ⊔ P i : Submodule F V).mkQ (w i))
  apply hw
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (d.relation x)
  have hi : x - w i ∈ H ⊔ P i := (Submodule.Quotient.eq _).mp (congrFun hx i)
  have hz : φ i (x - w i) = 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hi
    rw [← hab, map_add, d.killsH i _ ha, d.killsP i _ hb, add_zero]
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans hz)).symm

/-- If the codimensions inside H sum to less than its dimension, the
intersections H ∩ Pᵢ contain a common nonzero vector. -/
theorem selected_common_vector
    (ht : (∑ i, finrank F (H.map (P i).mkQ)) < finrank F H) :
    ∃ e : V, e ≠ 0 ∧ e ∈ H ∧ ∀ i, e ∈ P i := by
  have hn : ¬ Function.Injective (residues H P) := by
    intro hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_pi_fintype] at hdim
    exact ht.not_ge hdim
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hn)
  have hz : residues H P x = 0 := hx
  refine ⟨x, fun he => hne (Subtype.ext he), x.property, fun i => ?_⟩
  exact (Submodule.Quotient.mk_eq_zero (P i)).mp (congrArg Subtype.val (congrFun hz i))

/-- In the common-vector case the sum of the quotient dimensions is at
most dim V - dim H. Equivalently the dual annihilators sum directly in Hᵒ. -/
theorem StepTransverse.quotient_bound (h : StepTransverse H P)
    {e : V} (he : e ≠ 0) (heH : e ∈ H) (heP : ∀ i, e ∈ P i) :
    (∑ i, finrank F (V ⧸ (H ⊔ P i : Submodule F V))) + finrank F H ≤ finrank F V := by
  let q := LinearMap.pi fun i => (H ⊔ P i : Submodule F V).mkQ
  have hq : Function.Surjective q := h.quotient_surjective he heH heP
  have hker : H ≤ q.ker := by
    intro x hx
    exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left hx)
  have hr := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, finrank_pi_fintype] at hr
  have hle := Submodule.finrank_mono hker
  omega

/-- If S ≥ n then T ≥ k. The proof only needs a single transverse solution. -/
theorem StepTransverse.bound_of_le (h : StepTransverse H P)
    (hb : finrank F V ≤ ∑ i, finrank F (V ⧸ P i)) :
    finrank F H ≤ ∑ i, finrank F (H.map (P i).mkQ) := by
  by_contra! ht
  obtain ⟨e, he, heH, heP⟩ := selected_common_vector ht
  have hq := h.quotient_bound he heH heP
  simp_rw [selected_codim H (P _), Finset.sum_add_distrib] at hb
  omega

/-- Balanced dimensions in the form used with the conormal obstruction. -/
theorem StepTransverse.bound (h : StepTransverse H P)
    (hb : finrank F V = ∑ i, finrank F (V ⧸ P i)) :
    finrank F H ≤ ∑ i, finrank F (H.map (P i).mkQ) :=
  h.bound_of_le hb.le

/-- The same bound written with dimensions of the selected intersections. -/
theorem StepTransverse.intersection_bound (h : StepTransverse H P)
    (hb : finrank F V = ∑ i, finrank F (V ⧸ P i)) :
    finrank F H ≤ ∑ i, (finrank F H - finrank F ↥(H ⊓ P i)) := by
  refine (h.bound hb).trans (Finset.sum_le_sum fun i _ => ?_)
  have hr := residue_rank H (P i)
  omega

variable {F' V' : Type*} [Field F'] [AddCommGroup V'] [Module F' V']
  [FiniteDimensional F' V'] {H' : Submodule F' V'} {P' : ι → Submodule F' V'}
  {U' : ι → J → Submodule F' V'}

/-- Numerical transfer from a transverse reference configuration. Its selected
spaces may even be smaller and its intersection ranks larger. -/
theorem StepTransverse.transfer_le (h : StepTransverse H' P')
    (hn : finrank F' V' = finrank F V) (hk : finrank F' H' = finrank F H)
    (hP : ∀ i, finrank F' (P' i) ≤ finrank F (P i))
    (hK : ∀ i, finrank F ↥(H ⊓ P i) ≤ finrank F' ↥(H' ⊓ P' i))
    (hb : finrank F V ≤ ∑ i, finrank F (V ⧸ P i)) :
    finrank F H ≤ ∑ i, finrank F (H.map (P i).mkQ) := by
  have hb' : finrank F' V' ≤ ∑ i, finrank F' (V' ⧸ P' i) := by
    rw [hn]
    refine hb.trans (Finset.sum_le_sum fun i _ => ?_)
    have h₁ := (P' i).finrank_quotient_add_finrank
    have h₂ := (P i).finrank_quotient_add_finrank
    have hp := hP i
    omega
  rw [← hk]
  refine (h.bound_of_le hb').trans (Finset.sum_le_sum fun i _ => ?_)
  have h₁ := residue_rank H' (P' i)
  have h₂ := residue_rank H (P i)
  have hi := hK i
  omega

/-- Make the identical selections on the reference flags, over any field.
Each inactive slot contributes zero to both sums. -/
theorem JointTransverse.transfer_le (h : JointTransverse H' U')
    (hn : finrank F' V' = finrank F V) (hk : finrank F' H' = finrank F H)
    (hU : ∀ i j, finrank F' (U' i j) ≤ finrank F (U i j))
    (hK : ∀ i j, finrank F ↥(H ⊓ U i j) ≤ finrank F' ↥(H' ⊓ U' i j))
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j)
    (hb : finrank F V ≤ ∑ i, finrank F (V ⧸ P i)) :
    finrank F H ≤ ∑ i, finrank F (H.map (P i).mkQ) := by
  have hex (i : ι) : ∃ Q : Submodule F' V',
      (Q = ⊤ ∨ ∃ j, Q = U' i j) ∧ finrank F' Q ≤ finrank F (P i) ∧
      finrank F ↥(H ⊓ P i) ≤ finrank F' ↥(H' ⊓ Q) := by
    rcases sel i with hi | ⟨j, hi⟩
    · refine ⟨⊤, Or.inl rfl, ?_, ?_⟩
      · rw [hi, finrank_top, finrank_top, hn]
      · rw [hi, inf_top_eq, inf_top_eq, hk]
    · rw [hi]
      exact ⟨U' i j, Or.inr ⟨j, rfl⟩, hU i j, hK i j⟩
  choose Q sel' hQ hmeet using hex
  exact (h.selected sel').transfer_le hn hk hQ hmeet hb

/-- One transverse reference point with the same numerical ranks suffices
for every selected-step bound, including selections made over another field.
No embedding between the fields is assumed. -/
theorem JointTransverse.transfer (h : JointTransverse H' U')
    (hn : finrank F' V' = finrank F V) (hk : finrank F' H' = finrank F H)
    (hU : ∀ i j, finrank F' (U' i j) = finrank F (U i j))
    (hK : ∀ i j, finrank F' ↥(H' ⊓ U' i j) = finrank F ↥(H ⊓ U i j))
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j)
    (hb : finrank F V = ∑ i, finrank F (V ⧸ P i)) :
    finrank F H ≤ ∑ i, finrank F (H.map (P i).mkQ) :=
  h.transfer_le hn hk (fun i j => (hU i j).le) (fun i j => (hK i j).ge) sel hb.le

end ThreePlane
