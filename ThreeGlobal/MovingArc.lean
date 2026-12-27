module

public import ThreePlane.Divisor

/-!
# A linear arc through a hypothetical higher contact

A second lift forces a normalized Grassmannian velocity to annihilate
the common conormal image. Independent projections onto the solution
plane then give a linear change of each input frame. The original plane
remains nontransverse, while the graph of the velocity is also a solution.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open Module

section Projection

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
  {k : ℕ} {H : Submodule L V} {U : Fin k → Submodule L V}

/-- Extend a coordinate of H to the ambient space, killing an earlier
flag step on which the coordinate already vanishes inside H. -/
private theorem extend_killing (f : Dual L H) (S : Submodule L V)
    (hf : ∀ v : H, v.val ∈ S → f v = 0) :
    ∃ φ : Dual L V, (∀ v : H, φ v = f v) ∧ ∀ v ∈ S, φ v = 0 := by
  obtain ⟨g, hg⟩ := f.exists_extend
  have hg' (v : H) : g v = f v := LinearMap.congr_fun hg v
  have hmem : g ∈ (H ⊓ S : Submodule L V).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    exact (hg' ⟨v,hv.1⟩).trans (hf _ hv.2)
  rw [Subspace.dualAnnihilator_inf_eq] at hmem
  obtain ⟨ψ, hψ, φ, hφ, he⟩ := Submodule.mem_sup.mp hmem
  refine ⟨φ, ?_, (Submodule.mem_dualAnnihilator _).mp hφ⟩
  intro v
  rw [← hg', ← he, LinearMap.add_apply,
    (Submodule.mem_dualAnnihilator _).mp hψ v v.property, zero_add]

/-- The jth coordinate can be made zero on every preceding marked step. -/
private theorem flag_coordinate (hU : Monotone U) (b : Basis (Fin k) L H)
    (hb : ∀ j, (U j).comap H.subtype = Submodule.span L (b '' Set.Iic j)) (j : Fin k) :
    ∃ φ : Dual L V, (∀ v : H, φ v = b.coord j v) ∧
      ∀ i < j, ∀ v ∈ U i, φ v = 0 := by
  by_cases hj : 0 < j.val
  · let q : Fin k := ⟨j.val - 1, by omega⟩
    have hq : q < j := show j.val - 1 < j.val by omega
    have hz : (U q).comap H.subtype ≤ (b.coord j).ker := by
      rw [hb]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i < j := lt_of_le_of_lt hi hq
      rw [SetLike.mem_coe, LinearMap.mem_ker, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply, ite_eq_right hi'.ne']
    obtain ⟨φ, hφ, hkill⟩ := extend_killing (b.coord j) (U q) (fun _ h => hz h)
    refine ⟨φ, hφ, fun i hi v hv => hkill v (hU ?_ hv)⟩
    change i.val ≤ j.val - 1
    omega
  obtain ⟨φ, hφ⟩ := (b.coord j).exists_extend
  exact ⟨φ, fun v => LinearMap.congr_fun hφ v, fun i hi => by omega⟩

/-- A projection adapted to the entire nested list of marked steps. -/
private theorem flag_projection [FiniteDimensional L V] (hH : finrank L H = k)
    (hU : Monotone U) (hr : ∀ j, finrank L ↥(H ⊓ U j) = j.val + 1) :
    ∃ P : End L V, (∀ x, P x ∈ H) ∧ (∀ x ∈ H, P x = x) ∧
      ∀ j, ∀ x ∈ U j, P x ∈ U j := by
  have hm : Monotone (fun j => (U j).comap H.subtype) :=
    fun _ _ h => Submodule.comap_mono (hU h)
  have hd (j : Fin k) : finrank L ((U j).comap H.subtype) = j.val + 1 := by
    have hl : H ⊓ U j ≤ H := inf_le_left
    have he := (Submodule.comapSubtypeEquivOfLe hl).finrank_eq
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq, hr] at he
    exact he
  obtain ⟨b, hb⟩ := exists_adapted_basis hm hd hH
  choose φ hφ hkill using flag_coordinate hU b hb
  let P : End L V := ∑ j, (φ j).smulRight (b j : V)
  have hP (v : V) : P v = ∑ j, φ j v • (b j : V) := by
    simp only [P, LinearMap.sum_apply, LinearMap.smulRight_apply]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    rw [hP]
    exact H.sum_mem fun j _ => H.smul_mem _ (b j).property
  · intro x hx
    let y : H := ⟨x,hx⟩
    rw [hP]
    change (∑ j, φ j y • (b j : V)) = H.subtype y
    simp only [hφ, Basis.coord_apply]
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg H.subtype (b.sum_repr y)
  · intro i v hv
    rw [hP]
    apply (U i).sum_mem
    intro j _
    rcases le_or_gt j i with hji | hij
    · have hbj : b j ∈ (U i).comap H.subtype := by
        rw [hb]
        exact Submodule.subset_span ⟨j, hji, rfl⟩
      exact (U i).smul_mem _ hbj
    rw [hkill j i hij v hv, zero_smul]
    exact (U i).zero_mem

end Projection

section Transport

variable {L V ι J : Type*} [Field L] [AddCommGroup V] [Module L V]
  {H S : Submodule L V} {Y P r : End L V}

/-- Normalization uses the prescribed complement of H. -/
private theorem normalized_injective (hy : Y * r = Y) (hz : r * Y = 0) (t : L) :
    Function.Injective (1 + t • Y : End L V) := by
  have h₁ (v : V) : Y (r v) = Y v := LinearMap.congr_fun hy v
  have h₂ (v : V) : r (Y v) = 0 := LinearMap.congr_fun hz v
  intro v w he
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply] at he
  have hr : r v = r w := by
    simpa only [map_add, map_smul, h₂, smul_zero, add_zero] using congrArg r he
  have heq : Y v = Y w := by rw [← h₁ v, hr, h₁]
  rw [heq] at he
  exact add_right_cancel he

private theorem mapped_rank [FiniteDimensional L V] (S : Submodule L V)
    {T : End L V} (hT : Function.Injective T) : finrank L (S.map T) = finrank L S := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (hT h))

/-- The moving graph has a witness in each moving step. In the adapted
splitting the correction term lies in the step and is killed by P. -/
private theorem graph_row (hp : ∀ v, P v ∈ H) (hf : ∀ v ∈ H, P v = v)
    (hs : ∀ v ∈ S, P v ∈ S) (hy : ∀ v ∈ H ⊓ S, Y v ∈ H ⊔ S) (t : L) :
    (H ⊓ S : Submodule L V).map (1 + t • Y : End L V) ≤
      H.map (1 + t • Y : End L V) ⊓ S.map (1 + t • (P * Y * P) : End L V) := by
  rintro _ ⟨u, hu, rfl⟩
  have hw : Y u - P (Y u) ∈ S := by
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp (hy u hu)
    rw [← he, map_add, hf _ hv, add_sub_add_left_eq_sub]
    exact S.sub_mem hw (hs _ hw)
  have heq : P (u + t • (Y u - P (Y u))) = u := by
    rw [map_add, map_smul, map_sub, hf _ hu.1, hf _ (hp _), sub_self, smul_zero, add_zero]
  refine ⟨Submodule.mem_map_of_mem hu.1, ⟨u + t • (Y u - P (Y u)),
    S.add_mem hu.2 (S.smul_mem _ hw), ?_⟩⟩
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, mul_apply_eq_comp,
    heq]
  rw [smul_sub]
  abel

/-- The ambient H-sum can only decrease under changes with image
difference in H. -/
private theorem sum_le {B : End L V} (hb : ∀ v, B v ∈ H) (t : L) :
    H ⊔ S.map (1 + t • B : End L V) ≤ H ⊔ S := by
  refine sup_le le_sup_left ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (H ⊔ S).add_mem ((le_sup_right : S ≤ H ⊔ S) hv)
    ((le_sup_left : H ≤ H ⊔ S) (H.smul_mem _ (hb v)))

variable [Fintype ι]
  {U : ι → J → Submodule L V} {ω : Dual L (ι → End L V)} {A : ι → End L V}

/-- A common conormal still obstructs transversality when the frame
changes fix its trace representatives by left multiplication. -/
private theorem nontransverse (hn : Normal H U ω) (ha : Represents ω A)
    (T : ι → End L V) (hH : ∀ i, ∀ v ∈ H, T i v ∈ H)
    (hS : ∀ i j, H ⊔ (U i j).map (T i) ≤ H ⊔ U i j)
    (hA : ∀ i, T i * A i = A i) :
    ¬ JointTransverse H (fun i j => (U i j).map (T i)) := by
  intro ht
  apply hn.1
  apply LinearMap.ext
  intro Z
  obtain ⟨X, hx⟩ := ht Z
  have hz : ω (fun i => (X - Z i) * T i) = 0 := by
    apply hn.2 0
    intro i j v hv
    change (0 - (X - Z i) * T i) v ∈ H ⊔ U i j
    rw [zero_sub, LinearMap.neg_apply, mul_apply_eq_comp]
    exact (H ⊔ U i j).neg_mem (hS i j (hx i j (T i v)
      ⟨hH i _ hv.1, Submodule.mem_map_of_mem hv.2⟩))
  have he : ω (fun i => (X - Z i) * T i) = ω ((fun _ => X) - Z) := by
    rw [ha _, ha _]
    refine Finset.sum_congr rfl fun i _ => ?_
    change LinearMap.trace L V (A i * ((X - Z i) * T i)) =
      LinearMap.trace L V (A i * (X - Z i))
    rw [← mul_assoc, LinearMap.trace_mul_cycle, hA]
  have hd : ω (fun _ => X) = 0 := by
    apply hn.2 X
    intro i j v _
    change (X - X) v ∈ H ⊔ U i j
    simp
  rw [he, map_sub, hd, zero_sub, neg_eq_zero] at hz
  exact hz

end Transport

section Frames

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
  {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
  {H : Submodule L (Fin n → L)} {X Z : End L (Fin n → L)}

private theorem frame_change (b b' : Frame L (Fin n)) (T : End L (Fin n → L))
    (hb : ∀ j, b' j = T (b j)) :
    Function.Injective T ∧ ∀ q, Frame.flag b' q = (Frame.flag b q).map T := by
  constructor
  · let e := b.equiv b' (Equiv.refl _)
    have he : T = e.toLinearMap := by
      apply b.ext
      intro j
      exact (hb j).symm.trans (b.equiv_apply j b' (Equiv.refl _)).symm
    rw [he]
    exact e.injective
  intro q
  have he : (b' : Fin n → (Fin n → L)) = T ∘ b := funext hb
  rw [Frame.flag, Frame.flag, Frame.step, Frame.step, Submodule.map_span, Set.image_image, he]
  rfl

variable [Fintype ι]

/-- A hypothetical second lift produces two solutions along a linear
frame arc. The fixed solution remains nontransverse along the whole arc.
The graph velocity is normalized with respect to any given retraction r.
The frame identity alone guarantees invertibility for the chosen t. -/
theorem exists_arc (p : Frame.Shape a n m) (d : Frame.Divisorial K g)
    (h : Frame.Solution g a m H) (hx : CriticalAt H (Frame.steps g a m) X)
    (hz : ∀ i j, SecondLift H (Frame.steps g a m i j) X Z)
    (r : End L (Fin n → L)) (hr : ∀ v, r v ∈ H) (hfix : ∀ v ∈ H, r v = v) :
    ∃ (Y : End L (Fin n → L)) (B : ι → End L (Fin n → L)),
      Y ≠ 0 ∧ Y * r = Y ∧ r * Y = 0 ∧
      ∀ (t : L) (g' : ι → Frame L (Fin n)),
        (∀ i j, g' i j = (1 + t • B i : End L (Fin n → L)) (g i j)) →
        Frame.Solution g' a m H ∧
        Frame.Solution g' a m (H.map (1 + t • Y : End L (Fin n → L))) ∧
        ¬ JointTransverse H (Frame.steps g' a m) := by
  have he := Frame.expected p d h
  obtain ⟨ω, hn⟩ := Critical.normal ⟨X, hx⟩ he
  obtain ⟨A, ha, _⟩ := existsUnique_trace_tuple ω
  have rep : Represents ω A := ha
  have hpres := hx.preserve_shared (Frame.motions p d h) he hz hn rep
  let Y : End L (Fin n → L) := (1 - r) * X * r
  have hy (v : Fin n → L) : Y v = X (r v) - r (X (r v)) := rfl
  have hneq : Y ≠ 0 := by
    intro hzero
    apply hx.2
    apply action_eq_zero.mpr
    intro v hv
    have heq := hy v
    rw [hzero, LinearMap.zero_apply, hfix v hv, eq_comm, sub_eq_zero] at heq
    exact heq.symm ▸ hr (X v)
  have hyr : Y * r = Y := by
    apply LinearMap.ext
    intro v
    rw [mul_apply_eq_comp, hy, hfix _ (hr _), hy]
  have hry : r * Y = 0 := by
    apply LinearMap.ext
    intro v
    rw [mul_apply_eq_comp, hy, map_sub, hfix _ (hr _), sub_self, LinearMap.zero_apply]
  have hrow (i : ι) (j : Fin k) :
      ∀ v ∈ H ⊓ Frame.steps g a m i j, Y v ∈ H ⊔ Frame.steps g a m i j := by
    intro v hv
    rw [hy, hfix _ hv.1]
    exact (H ⊔ Frame.steps g a m i j).sub_mem (hx.vertical i j v hv)
      ((le_sup_left : H ≤ H ⊔ Frame.steps g a m i j) (hr _))
  choose P hp hf hs using fun i =>
    flag_projection h.1 (Frame.steps_mono g a p.rows p.bound i) (Frame.exact_ranks p d h i)
  let B (i : ι) := P i * Y * P i
  have hB (i : ι) (v : Fin n → L) : B i v ∈ H := hp i _
  have hkill (i : ι) (v : Fin n → L) : B i (A i v) = 0 := by
    have hv : A i v ∈ shared A :=
      (le_iSup (fun j => LinearMap.range (A j)) i) ((A i).mem_range_self v)
    have hw : A i v ∈ H := rep.shared_le hn hv
    have hz' : X (A i v) ∈ H := hpres (Submodule.mem_map_of_mem hv)
    change P i (Y (P i (A i v))) = 0
    rw [hf i _ hw, hy, hfix _ hw, hfix _ hz', sub_self, map_zero]
  refine ⟨Y, B, hneq, hyr, hry, ?_⟩
  intro t g' hg'
  let T (i : ι) : End L (Fin n → L) := 1 + t • B i
  have hT (i : ι) := frame_change (g i) (g' i) (T i) (hg' i)
  have hm (i : ι) (j : Fin k) :
      Frame.steps g' a m i j = (Frame.steps g a m i j).map (T i) := (hT i).2 _
  have hH (i : ι) (v : Fin n → L) (hv : v ∈ H) : T i v ∈ H :=
    H.add_mem hv (H.smul_mem _ (hB i v))
  have hY := normalized_injective hyr hry t
  refine ⟨⟨h.1, ?_⟩, ⟨(mapped_rank H hY).trans h.1, ?_⟩, ?_⟩
  · intro i j
    rw [hm]
    have hl : (H ⊓ Frame.steps g a m i j : Submodule L (Fin n → L)).map (T i) ≤
        H ⊓ (Frame.steps g a m i j).map (T i) := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hH i v hv.1, Submodule.mem_map_of_mem hv.2⟩
    exact (h.2 i j).trans ((mapped_rank _ (hT i).1).ge.trans (Submodule.finrank_mono hl))
  · intro i j
    rw [hm]
    have hl := graph_row (hp i) (hf i) (hs i j) (hrow i j) t
    exact (h.2 i j).trans ((mapped_rank _ hY).ge.trans (Submodule.finrank_mono hl))
  · rw [show Frame.steps g' a m = fun i j => (Frame.steps g a m i j).map (T i) from
      funext fun i => funext (hm i)]
    apply nontransverse hn rep T hH (fun i _ => sum_le (hB i) t)
    intro i
    apply LinearMap.ext
    intro v
    simp only [T, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, hkill, smul_zero, add_zero]

end Frames

end ThreePlane.Moving
