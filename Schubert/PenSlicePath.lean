module

public import Schubert.PenMember

@[expose] public section

/-! # Moving a single input plane

Present the two tuples using identical frames at all fixed indices. The
interpolating complex line of frames stays in that slice. A polynomial
nonzero at the first endpoint bounds the exceptional parameters by a
finite set, which a path in the line can avoid.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag Global FrameMap Intrinsic Analytic FrameInputs Pair MvPolynomial
open scoped Polynomial Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

/-- The transverse inputs with every plane except the one at `i` fixed. -/
def fixedSlice (P : Flag ℂ α β a i) : Set (Locus α β a) :=
  {B | ∀ j : {j // j ≠ i}, (B.val j.val).toSubmodule = P.fixed j}

private theorem match_frames (hk : 0 < Fintype.card α) {P : Flag ℂ α β a i}
    {X : Good α β a} (hx : present X ∈ fixedSlice P) (y : fixedSlice P) :
    ∃ Y : Good α β a, present Y = y.val ∧ ∀ j, j ≠ i → frame Y.val j = frame X.val j := by
  obtain ⟨Y,hY⟩ := present_surjective hk y.val
  let Z := (frameEquiv ℂ α β (fun j => Fintype.card β - a j)).symm
    (fun j => if j = i then frame Y.val j else frame X.val j)
  have fixed (j) (hj : j ≠ i) : frame Z j = frame X.val j := by
    simp [Z,frame_frameEquiv_symm,hj]
  have moving : frame Z i = frame Y.val i := by simp [Z,frame_frameEquiv_symm]
  have inj (j) : Function.Injective (frame Z j) := by
    by_cases hj : j = i
    · subst j
      rw [moving]
      exact Y.property.choose i
    · rw [fixed j hj]
      exact X.property.choose j
  have eq : inputPoints Z inj = y.val.val := by
    funext j
    apply Module.Grassmannian.ext
    change LinearMap.range (frame Z j) = _
    by_cases hj : j = i
    · subst j
      rw [moving,← hY]
      rfl
    · rw [fixed j hj]
      exact (hx ⟨j,hj⟩).trans (y.property ⟨j,hj⟩).symm
  have trans : Transverse (a:=a) (inputPoints Z inj) := by rw [eq]; exact y.val.property
  exact ⟨⟨Z,inj,trans⟩,Subtype.ext eq,fixed⟩

private theorem finite_parameters {J : Type} (u v : J → ℂ) {p : MvPolynomial J ℚ}
    (hp : aeval u p ≠ 0) : {s : ℂ | aeval (interpolate u v s) p = 0}.Finite := by
  let z : J → ℂ[X] := fun j => Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j - u j)
  let f : ℂ[X] := aeval z p
  have ev (s : ℂ) : f.eval s = aeval (interpolate u v s) p := by
    unfold f
    rw [Pair.eval_tuple]
    congr 2
    funext j
    simp [z,interpolate]
  have nz : f ≠ 0 := by
    intro hf
    apply hp
    simpa [hf] using (ev 0).symm
  refine (Polynomial.finite_setOfPred_isRoot nz).subset (fun s hs => ?_)
  exact (ev s).trans hs

omit [Fintype α] in
private theorem fixed_during_interpolation (X Y : TargetSpace α β a) (s : ℂ) (j : ι)
    (hj : frame Y j = frame X j) :
    frame ((tEquiv (a:=a)).symm
      (interpolate (tEquiv (a:=a) X) (tEquiv (a:=a) Y) s)) j = frame X j := by
  let e := tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)
  have eq : e.symm (interpolate (e X) (e Y) s) = X + s • (Y - X) := by
    change e.symm (e X + s • (e Y - e X)) = _
    rw [map_add,map_smul,map_sub,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  change frame (e.symm (interpolate (e X) (e Y) s)) j = _
  rw [eq,← frameEquiv_apply, map_add, map_smul, map_sub]
  simp [hj]

/-- Any two transverse inputs in the same fixed slice can be joined by
varying only the remaining input in its full Grassmannian. -/
theorem slice_joined [Fintype ι] (hk : 0 < Fintype.card α) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (P : Flag ℂ α β a i) (x y : fixedSlice P) : Joined x y := by
  obtain ⟨X,hX⟩ := present_surjective hk x.val
  have hx : present X ∈ fixedSlice P := hX.symm ▸ x.property
  obtain ⟨Y,hY,fixed⟩ := match_frames hk hx y
  let u := tEquiv (a:=a) X.val
  let v := tEquiv (a:=a) Y.val
  let W := fun s => (tEquiv (a:=a)).symm (interpolate u v s)
  let V : Set (TargetSpace α β a) := {F | ∃ h : ∀ j, Function.Injective (frame F j),
    Transverse (a:=a) (inputPoints F h)}
  have w0 : W 0 = X.val := by simp [W,u]
  have w1 : W 1 = Y.val := by simp [W,v]
  have goodX : (tEquiv (a:=a)).symm u ∈ V := by
    unfold u
    rw [LinearEquiv.symm_apply_apply]
    exact X.property
  obtain ⟨p,hp,cert⟩ := PenAvoid.near_good hk cap total u goodX
  have bad : (W ⁻¹' V)ᶜ.Countable := by
    refine (finite_parameters u v hp).countable.mono (fun s hs => ?_)
    exact Classical.byContradiction fun hn => hs (cert _ hn)
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have pc := bad.isPathConnected_compl_of_one_lt_rank rank
  rw [compl_compl] at pc
  have h0 : (0:ℂ) ∈ W ⁻¹' V := by rw [Set.mem_preimage,w0]; exact X.property
  have h1 : (1:ℂ) ∈ W ⁻¹' V := by rw [Set.mem_preimage,w1]; exact Y.property
  have path := (joinedIn_iff_joined h0 h1).mp (pc.joinedIn _ h0 _ h1)
  let Z : (W ⁻¹' V) → Good α β a := fun s => ⟨W s.val,s.property⟩
  have cz : Continuous Z := ((target_continuous (interpolate_continuous u v)).comp
    continuous_subtypeVal).subtype_mk _
  have mem (s : W ⁻¹' V) : present (Z s) ∈ fixedSlice P := by
    intro j
    change LinearMap.range (frame (W s.val) j.val) = _
    rw [fixed_during_interpolation X.val Y.val s.val j.val (fixed j.val j.property)]
    exact hx j
  let F : (W ⁻¹' V) → fixedSlice P := fun s => ⟨present (Z s),mem s⟩
  have cf : Continuous F := (continuous_present.comp cz).subtype_mk _
  have ex : F ⟨0,h0⟩ = x := Subtype.ext ((congrArg present (show Z ⟨0,h0⟩ = X from
    Subtype.ext w0)).trans hX)
  have ey : F ⟨1,h1⟩ = y := Subtype.ext ((congrArg present (show Z ⟨1,h1⟩ = Y from
    Subtype.ext w1)).trans hY)
  rw [← ex,← ey]
  exact path.map cf

end Schubert.OneInput
