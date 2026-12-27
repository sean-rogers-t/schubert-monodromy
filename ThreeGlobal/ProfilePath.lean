module

public import ThreeGlobal.ProfileLink

/-!
# A common specialization family for aligned pairs

After transporting the second point back into the bases of the first,
both sets of arrows preserve the same two systems of subspaces. This
condition is linear in the arrows. Move the vertex bases simultaneously
along lines from the identity to the given changes of bases. Localizing
at the two endpoints makes every moving basis invertible at once.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Pair Matrix

variable {L A ι : Type} [Field L] [CommRing A] [Algebra L A] {m d r k n : ℕ}
    {h : ι → Fin (n + 1) → ℕ}

open Polynomial in
private theorem parameter (L : Type) [Field L] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra L A) (_ : IsDomain A)
      (w w' : A →ₐ[L] L) (t : A),
      w t = 0 ∧ w' t = 1 ∧ ∀ x : A, IsUnit (w x) → IsUnit (w' x) → IsUnit x := by
  let p : L[X] →ₐ[L] L := aeval 0
  let q : L[X] →ₐ[L] L := aeval 1
  let S : Submonoid L[X] :=
    { carrier := {f | IsUnit (p f) ∧ IsUnit (q f)}
      one_mem' := by simp
      mul_mem' := by
        intro f g hf hg
        exact ⟨(map_mul p f g).symm ▸ hf.1.mul hg.1, (map_mul q f g).symm ▸ hf.2.mul hg.2⟩ }
  have hs : S ≤ nonZeroDivisors L[X] :=
    le_nonZeroDivisors_of_noZeroDivisors fun h => h.1.ne_zero (map_zero p)
  let D := Localization S
  let j := algebraMap L[X] D
  have hp (s : S) : IsUnit (p s.val) := s.property.1
  have hq (s : S) : IsUnit (q s.val) := s.property.2
  let w : D →ₐ[L] L := IsLocalization.liftAlgHom hp
  let w' : D →ₐ[L] L := IsLocalization.liftAlgHom hq
  have wp (f) : w (j f) = p f :=
    IsLocalization.lift_eq (S := D) (g := p.toRingHom) hp f
  have wq (f) : w' (j f) = q f :=
    IsLocalization.lift_eq (S := D) (g := q.toRingHom) hq f
  refine ⟨D, inferInstance, inferInstance, IsLocalization.isDomain_of_le_nonZeroDivisors D hs,
    w, w', j X, (wp X).trans (aeval_X _), (wq X).trans (aeval_X _), ?_⟩
  intro x hx hx'
  obtain ⟨⟨f,s⟩, he⟩ := IsLocalization.surj S x
  change x * j s.val = j f at he
  have hf : f ∈ S := by
    change IsUnit (p f) ∧ IsUnit (q f)
    rw [← wp, ← wq, ← he, map_mul, map_mul, wp, wq]
    exact ⟨hx.mul (hp s), hx'.mul (hq s)⟩
  apply isUnit_of_mul_isUnit_left (y := j s.val)
  rw [he]
  exact IsLocalization.map_units D (⟨f, hf⟩ : S)

private def line (t : A) (M N : Matrix (Fin m) (Fin d) L) : Matrix (Fin m) (Fin d) A :=
  (1 - t) • M.map (algebraMap L A) + t • N.map (algebraMap L A)

private theorem line_zero (w : A →ₐ[L] L) {t : A} (ht : w t = 0)
    (M N : Matrix (Fin m) (Fin d) L) : (line t M N).map w.toRingHom = M := by
  ext i j
  simp [line, ht]

private theorem line_one (w : A →ₐ[L] L) {t : A} (ht : w t = 1)
    (M N : Matrix (Fin m) (Fin d) L) : (line t M N).map w.toRingHom = N := by
  ext i j
  simp [line, ht]

private theorem basis_path (w w' : A →ₐ[L] L) {t : A} (ht : w t = 0) (ht' : w' t = 1)
    (hu : ∀ x : A, IsUnit (w x) → IsUnit (w' x) → IsUnit x)
    (g : GeneralLinearGroup (Fin d) L) :
    ∃ G : GeneralLinearGroup (Fin d) A,
      GeneralLinearGroup.map w.toRingHom G = 1 ∧ GeneralLinearGroup.map w'.toRingHom G = g := by
  let M := line t 1 g.val
  have h₀ : M.map w.toRingHom = 1 := line_zero w ht _ _
  have h₁ : M.map w'.toRingHom = g.val := line_one w' ht' _ _
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply hu
    · change IsUnit (w.toRingHom M.det)
      rw [RingHom.map_det]
      change IsUnit (M.map w.toRingHom).det
      rw [h₀, Matrix.det_one]
      exact isUnit_one
    · change IsUnit (w'.toRingHom M.det)
      rw [RingHom.map_det]
      change IsUnit (M.map w'.toRingHom).det
      rw [h₁]
      exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  exact ⟨hM.unit, Units.ext h₀, Units.ext h₁⟩

private theorem good_move (G : GeneralLinearGroup (Fin d) A)
    {W : Submodule A (Fin d → A)} (hw : Good r W) : Good r (W.map G.val.mulVecLin) := by
  obtain ⟨X, D, hd, rfl⟩ := hw
  refine ⟨G.val * X, D * (G⁻¹).val, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G⁻¹).val, Units.inv_mul, Matrix.one_mul, hd]
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

private theorem plane_eval (w : A →ₐ[L] L) (G : GeneralLinearGroup (Fin d) A)
    {W : Submodule L (Fin d → L)} (hw : Good r W) :
    extend w.toRingHom ((extend (algebraMap L A) W).map G.val.mulVecLin) =
      W.map (GeneralLinearGroup.map w.toRingHom G).val.mulVecLin := by
  obtain ⟨X, _, _, rfl⟩ := hw
  have hx : (X.map (algebraMap L A)).map w.toRingHom = X :=
    Matrix.ext fun _ _ => w.commutes _
  rw [extend_range, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul, extend_range,
    Matrix.map_mul, hx, Matrix.mulVecLin_mul, LinearMap.range_comp]
  rfl

private def transport (g : GeneralLinearGroup (Fin d) A) (f : GeneralLinearGroup (Fin m) A)
    (M : Matrix (Fin m) (Fin d) A) : Matrix (Fin m) (Fin d) A :=
  f.val * M * (g⁻¹).val

private theorem transport_id (M : Matrix (Fin m) (Fin d) A) : transport 1 1 M = M := by
  rw [transport, inv_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]

private theorem transport_inv (g : GeneralLinearGroup (Fin d) A)
    (f : GeneralLinearGroup (Fin m) A) (M : Matrix (Fin m) (Fin d) A) :
    transport g f (transport g⁻¹ f⁻¹ M) = M := by
  rw [transport, transport, inv_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private theorem transport_eval (w : A →ₐ[L] L) (g : GeneralLinearGroup (Fin d) A)
    (f : GeneralLinearGroup (Fin m) A) (M : Matrix (Fin m) (Fin d) A) :
    (transport g f M).map w.toRingHom = transport (GeneralLinearGroup.map w.toRingHom g)
      (GeneralLinearGroup.map w.toRingHom f) (M.map w.toRingHom) := by
  rw [transport, transport, ← map_inv, Matrix.map_mul, Matrix.map_mul]
  rfl

private theorem carries_transport (g : GeneralLinearGroup (Fin d) A)
    (f : GeneralLinearGroup (Fin m) A) {M : Matrix (Fin m) (Fin d) A}
    {W : Submodule A (Fin d → A)} {Z : Submodule A (Fin m → A)}
    (hm : Carries M W Z) :
    Carries (transport g f M) (W.map g.val.mulVecLin) (Z.map f.val.mulVecLin) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨M *ᵥ x, hm x hx, ?_⟩
  rw [transport, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

private theorem carries_back (g : GeneralLinearGroup (Fin d) A)
    (f : GeneralLinearGroup (Fin m) A) {M : Matrix (Fin m) (Fin d) A}
    {W : Submodule A (Fin d → A)} {Z : Submodule A (Fin m → A)}
    (hm : Carries M (W.map g.val.mulVecLin) (Z.map f.val.mulVecLin)) :
    Carries (transport g⁻¹ f⁻¹ M) W Z := by
  have hb := carries_transport g⁻¹ f⁻¹ hm
  rw [← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_mul, Units.inv_mul, Units.inv_mul, Matrix.mulVecLin_one,
    Matrix.mulVecLin_one, Submodule.map_id, Submodule.map_id] at hb
  exact hb

private theorem carries_line (t : A) {M N : Matrix (Fin m) (Fin d) L}
    {W : Submodule L (Fin d → L)} {Z : Submodule L (Fin m → L)}
    (hm : Carries M W Z) (hn : Carries N W Z) :
    Carries (line t M N) (extend (algebraMap L A) W) (extend (algebraMap L A) Z) := by
  intro x hx
  rw [line, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hm.extend _ x hx))
    (Submodule.smul_mem _ _ (hn.extend _ x hx))

private theorem assemble
    (P Q : ∀ v : ArmVertex ι n, Submodule A (Fin (armDim v) → A))
    (M : ∀ b : ArmArrow ι n,
      Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) A)
    (hp : ∀ v, Good (armRank h k v) (P v)) (hq : ∀ v, Good (armRank h k v) (Q v))
    (hl : ∀ b, Carries (M b) (P (armSource b)) (P (armTarget b)))
    (hr : ∀ b, Carries (M b) (Q (armSource b)) (Q (armTarget b))) :
    ∃ x : ChainPair h k A, (∀ v, x.leftAt v = P v) ∧ (∀ v, x.rightAt v = Q v) ∧
      ∀ b, x.matrixAt b = M b := by
  refine ⟨{
    ar := fun i => ⟨fun j => M (i, some j), M (i, none)⟩
    H := P none
    P := Q none
    goodH := hp none
    goodP := hq none
    left := fun i =>
      { W := fun j => P (some (i, j))
        good := fun j => hp (some (i, j))
        step := fun j => hl (i, some j)
        terminal := hl (i, none) }
    right := fun i =>
      { W := fun j => Q (some (i, j))
        good := fun j => hq (some (i, j))
        step := fun j => hr (i, some j)
        terminal := hr (i, none) } }, ?_, ?_, ?_⟩
  · rintro (_ | ⟨i, j⟩) <;> rfl
  · rintro (_ | ⟨i, j⟩) <;> rfl
  rintro ⟨i, _ | j⟩ <;> rfl

/-- A single integral family interpolates any two pairs with matching
vertex subspaces up to simultaneous changes of bases. -/
theorem linked_of_aligned {z z' : ChainPair h k L} (a : Aligned z z') : Linked z z' := by
  obtain ⟨D, _, _, _, w, w', t, ht, ht', hu⟩ := parameter L
  choose g gl gr using a
  choose G hG hG' using fun v => basis_path w w' ht ht' hu (g v)
  let P := fun v => (extend (algebraMap L D) (z.leftAt v)).map (G v).val.mulVecLin
  let Q := fun v => (extend (algebraMap L D) (z.rightAt v)).map (G v).val.mulVecLin
  let N := fun b => transport (g (armSource b))⁻¹ (g (armTarget b))⁻¹ (z'.matrixAt b)
  let M := fun b => transport (G (armSource b)) (G (armTarget b)) (line t (z.matrixAt b) (N b))
  have hl (b) : Carries (M b) (P (armSource b)) (P (armTarget b)) := by
    apply carries_transport
    apply carries_line t (z.carries_leftAt b)
    apply carries_back
    rw [gl, gl]
    exact z'.carries_leftAt b
  have hr (b) : Carries (M b) (Q (armSource b)) (Q (armTarget b)) := by
    apply carries_transport
    apply carries_line t (z.carries_rightAt b)
    apply carries_back
    rw [gr, gr]
    exact z'.carries_rightAt b
  obtain ⟨x, xp, xq, xm⟩ := assemble (h := h) (k := k) P Q M
    (fun v => good_move _ ((z.good_leftAt v).extend _))
    (fun v => good_move _ ((z.good_rightAt v).extend _)) hl hr
  refine ⟨D, inferInstance, inferInstance, inferInstance, w, w', x, ?_, ?_⟩
  · apply ChainPair.ext_at
    · intro v
      rw [ChainPair.leftAt_map, xp, plane_eval w _ (z.good_leftAt v),
        hG, Units.val_one, Matrix.mulVecLin_one, Submodule.map_id]
    · intro v
      rw [ChainPair.rightAt_map, xq, plane_eval w _ (z.good_rightAt v),
        hG, Units.val_one, Matrix.mulVecLin_one, Submodule.map_id]
    intro b
    rw [ChainPair.matrixAt_map, xm, transport_eval, hG, hG, line_zero w ht, transport_id]
  apply ChainPair.ext_at
  · intro v
    rw [ChainPair.leftAt_map, xp, plane_eval w' _ (z.good_leftAt v), hG', gl]
  · intro v
    rw [ChainPair.rightAt_map, xq, plane_eval w' _ (z.good_rightAt v), hG', gr]
  intro b
  rw [ChainPair.matrixAt_map, xm, transport_eval, hG', hG', line_one w' ht', transport_inv]

end ThreePlane.Profile
