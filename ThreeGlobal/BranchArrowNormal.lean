module

public import ThreeGlobal.BranchArrowCollision
import Schubert.PenSimpleGeneric

/-!
# Common tangent hyperplane at a critical arrow tuple

The affine arrow entries at a divisor are independent after deleting
one entry. Differentiating over the constants realizes arbitrary
velocities in the remaining entries simultaneously at every packet.
Thus any two packets with a nonsurjective differential have the
same image.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n m : ℕ}
  {ar : ι → Arrows n L} {H P : Packet ι n L}

/-- The attainable perturbations of the ambient arrows at the packet. -/
def attained (ar : ι → Arrows n L) (H : Packet ι n L) : Submodule L (Motions ι n L) where
  carrier := {N | ∃ Z : Changes ι n L, ∀ b : ArmArrow ι n,
    N b - deltaAt ar Z b ∈ stable (H (armSource b)) (H (armTarget b))}
  zero_mem' := ⟨0, fun b => by simp [deltaAt]⟩
  add_mem' := by
    rintro M N ⟨X,hX⟩ ⟨Y,hY⟩
    refine ⟨X+Y, fun b => ?_⟩
    change (M+N) b - delta ar (X+Y) b ∈ _
    rw [map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _ (hX b) (hY b)
  smul_mem' := by
    rintro c N ⟨X,hX⟩
    refine ⟨c • X, fun b => ?_⟩
    change (c • N) b - delta ar (c • X) b ∈ _
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub]
    exact Submodule.smul_mem _ _ (hX b)

theorem mem_attained (N : Motions ι n L) :
    N ∈ attained ar H ↔ ∃ Z : Changes ι n L, ∀ b : ArmArrow ι n,
      N b - deltaAt ar Z b ∈ stable (H (armSource b)) (H (armTarget b)) := Iff.rfl

theorem attained_ne_of_morphism [Fintype ι] (h : Balanced ar H)
    (hf : ¬HomZero ar ⊥ H H ⊤) : attained ar H ≠ ⊤ := by
  intro he
  apply hf
  apply homZero_of_solve (bot_preserved ar) h.keep h.keep (top_preserved ar) bot_le le_top
  · intro N _ _
    obtain ⟨Z, hz⟩ := (mem_attained (ar := ar) (H := H) N).mp (by rw [he]; exact Submodule.mem_top)
    refine ⟨Z, ?_, fun _ _ _ => Submodule.mem_top, hz⟩
    intro v x hx
    change x = 0 at hx
    rw [hx, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  simpa only [rk_bot, rk_top, sub_zero] using h.zero

private theorem diff_matrix (D : Derivation K L L)
    (M : Matrix (Fin m) (Fin n) L) (x : Fin n → L) :
    D ∘ (M *ᵥ x) = M *ᵥ (D ∘ x) + (M.map D) *ᵥ x := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Matrix.map_apply]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem derived_attained (D : Derivation K L L) (h : preserved ar H) :
    (fun b => (matrixOf ar b).map D) ∈ attained ar H := by
  choose A ha hf using fun v => matrix_projection (H v)
  have hd (v) (x) (hx : x ∈ H v) : D ∘ x - (A v).map D *ᵥ x ∈ H v := by
    have e := diff_matrix D (A v) x
    rw [hf v x hx] at e
    rw [e, add_sub_cancel_right]
    exact ha _ _
  apply (mem_attained _).mpr
  refine ⟨fun v => (A v).map D, ?_⟩
  intro b x hx
  have ht := (H (armTarget b)).sub_mem (hd _ _ (h b _ hx)) (h b _ (hd _ _ hx))
  rw [diff_matrix, Matrix.mulVec_sub] at ht
  rw [deltaAt, Matrix.sub_mulVec, Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  convert ht using 1
  abel

variable [CharZero K] [Fintype ι]

theorem defect_one (ht : (entryIdeal K (entries ar)).height = 1) :
    ∃ U : Motions ι n L, ∀ N : Motions ι n L, ∃ c : L,
      ∀ H : Packet ι n L, preserved ar H → N - c • U ∈ attained ar H := by
  classical
  let := Fintype.ofFinite (Entry ι n)
  obtain ⟨p, hp⟩ := entryIdeal_principal_of_height_le_one ht.le
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp (show p.vars ≠ ∅ from by
    intro h
    have eq := generator_eq_zero_of_vars_empty hp h
    exact Ideal.ne_bot_of_height_eq_one ht (hp.trans (Ideal.span_singleton_eq_bot.mpr eq)))
  let e := fun b : ArmArrow ι n => Matrix.of fun s t =>
    if (⟨b,s,t⟩ : Entry ι n) = i then (1 : L) else 0
  refine ⟨e, fun N => ?_⟩
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨D, hD⟩ := Schubert.PenSimple.prescribe (independent_except_of_principal hp hi)
    (fun t => N t.val.1 t.val.2.1 t.val.2.2)
  let c := N i.1 i.2.1 i.2.2 - D (entries ar i)
  have eq : N - c • e = fun b => (matrixOf ar b).map D := by
    funext b
    ext s t
    have he (j : Entry ι n) :
        N j.1 j.2.1 j.2.2 - c * (if j = i then 1 else 0) = D (entries ar j) := by
      by_cases h : j = i
      · subst j
        rw [ite_eq_left rfl, mul_one, show c = _ from rfl, sub_sub_cancel]
      rw [ite_eq_right h, mul_zero, sub_zero]
      exact (hD ⟨j,h⟩).symm
    exact he ⟨b,s,t⟩
  exact ⟨c, fun H h => eq.symm ▸ derived_attained D h⟩

theorem common_image (ht : (entryIdeal K (entries ar)).height = 1)
    (ha : preserved ar H) (hb : preserved ar P)
    (crit : attained ar H ≠ ⊤) : attained ar H ≤ attained ar P := by
  obtain ⟨U, hu⟩ := defect_one ht
  have hn : U ∉ attained ar H := by
    intro hU
    apply crit
    apply eq_top_iff.mpr
    intro N _
    obtain ⟨c, hc⟩ := hu N
    have e := (attained ar H).add_mem (hc H ha) ((attained ar H).smul_mem c hU)
    rwa [sub_add_cancel] at e
  intro N hN
  obtain ⟨c, hc⟩ := hu N
  have he : c = 0 := by
    by_contra h
    apply hn
    have e := (attained ar H).smul_mem c⁻¹ ((attained ar H).sub_mem hN (hc H ha))
    rwa [sub_sub_cancel, inv_smul_smul₀ h] at e
  simpa only [he, zero_smul, sub_zero] using hc P hb

/-- Perturbations supported from outside the intersection to inside
the sum preserve the common obstruction. -/
theorem critical_between (ht : (entryIdeal K (entries ar)).height = 1)
    (ha : preserved ar H) (hb : preserved ar P)
    (ca : attained ar H ≠ ⊤) (cb : attained ar P ≠ ⊤)
    {T : Packet ι n L} (hl : H ⊓ P ≤ T) (hu : T ≤ H ⊔ P)
    {ar' : ι → Arrows n L}
    (he : ∀ b x, x ∈ (H ⊓ P) (armSource b) →
      (matrixOf ar' b - matrixOf ar b) *ᵥ x = 0)
    (hf : ∀ b x, (matrixOf ar' b - matrixOf ar b) *ᵥ x ∈ (H ⊔ P) (armTarget b)) :
    attained ar' T ≠ ⊤ := by
  have hle : attained ar' T ≤ attained ar H := by
    intro N hN
    obtain ⟨Z, hz⟩ := (mem_attained _).mp hN
    have h (b) : N b - deltaAt ar Z b ∈
        stable (H (armSource b)) (H (armTarget b)) ⊔
        stable (P (armSource b)) (P (armTarget b)) := by
      rw [stable_sup]
      intro x hx
      have ht' := (H ⊔ P) (armTarget b) |>.sub_mem (hu _ (hz b x (hl _ hx)))
        (hf b (Z (armSource b) *ᵥ x))
      have eq := he b x hx
      rw [Matrix.sub_mulVec, sub_eq_zero] at eq
      simp only [deltaAt, Matrix.sub_mulVec, ← mulVec_mulVec, eq] at ht' ⊢
      convert ht' using 1
      abel
    choose U hU V hV e using fun b => Submodule.mem_sup.mp (h b)
    have v : V ∈ attained ar P := (mem_attained _).mpr ⟨0,
      fun b => by
        rw [deltaAt, Pi.zero_apply, Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
          sub_zero]
        exact hV b⟩
    have u : N - V ∈ attained ar H := (mem_attained _).mpr ⟨Z, fun b => by
      rw [Pi.sub_apply, sub_right_comm, ← e, add_sub_cancel_right]
      exact hU b⟩
    simpa only [sub_add_cancel] using (attained ar H).add_mem u (common_image ht hb ha cb v)
  exact fun h => ca (eq_top_iff.mpr (h ▸ hle))

end Branch

end ThreePlane.Exchange
