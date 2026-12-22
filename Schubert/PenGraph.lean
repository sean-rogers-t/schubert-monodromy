module

public import Schubert.PenProjection

@[expose] public section

/-!
# An analytic inverse coordinate on the unmarked solution plane

On a fixed finite frame fiber a nonzero vertical tangent must move
the solution graph. Otherwise its whole affine line would remain in
that fiber. At a branch point the local inverse on the marked chart
gives a nonzero tangent. One scalar entry of the unmarked graph then
has a local analytic inverse by the one-variable inverse theorem.
-/

noncomputable section

namespace Schubert.PenLocal
open Filter Topology FrameMap Analytic
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

omit [Fintype ι] in
/-- A vertical tangent in a finite fiber is detected by its graph variation. -/
theorem kernel_graph {z w : SFrame ℂ α β a}
    (fin : Finite {u : SFrame ℂ α β a // forget u = forget z})
    (hw : differential z w = 0) (ne : w ≠ 0) : w.1.1 ≠ 0 := by
  intro H
  have hg : w.2.2.1 = 0 := congrArg (fun t => t.2.2.1) hw
  have hb (i : ι) : w.2.2.2 i = 0 := by
    have h := congrArg (fun t => t.2.2.2 i) hw
    simpa [lin, H, hg] using h
  have l : lin z w = 0 := hw
  have q : qw0 w = 0 := by funext i; simp [qw0, hg]
  have Q : quadratic z w = 0 := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext q (Prod.ext rfl (funext fun i => ?_)))
    · simp [quadratic, q, H, hb]
    · simp [quadratic, H]
  have C : cubic w = 0 := Prod.ext (funext fun i => by simp [cubic, H]) rfl
  have hz (s : ℂ) : forget (z + s • w) = forget z := by
    rw [expansion, l, Q, C]
    simp
  let F : ℂ → {u : SFrame ℂ α β a // forget u = forget z} :=
    fun s => ⟨z + s • w, hz s⟩
  have inj : Function.Injective F := fun _ _ e =>
    smul_left_injective ℂ ne (add_left_cancel (congrArg Subtype.val e))
  have := Finite.of_injective F inj
  exact not_finite ℂ

/-- An analytic inverse coordinate on the marked lift yields one on a
single entry of its graph, since the projection is stationary. -/
theorem graph_inverse (Z : ℂ → SFrame ℂ α β a) (u : SFrame ℂ α β a → ℂ)
    (V : TargetSpace α β a)
    (az : AnalyticAt ℂ (fun s => sEquiv (a:=a) (Z s)) 0)
    (au : AnalyticAt ℂ (fun y : Src α β a => u ((sEquiv (a:=a)).symm y)) (sEquiv (a:=a) (Z 0)))
    (eq : ∀ᶠ s in 𝓝 0, forget (Z s) = forget (Z 0) + s ^ 2 • V ∧ u (Z s) = s)
    (fin : Finite {w : SFrame ℂ α β a // forget w = forget (Z 0)}) :
    ∃ (r : β) (c : α) (g : ℂ → ℂ),
      deriv (fun s => (Z s).1.1 r c) 0 ≠ 0 ∧ AnalyticAt ℂ g ((Z 0).1.1 r c) ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), g ((Z s).1.1 r c) = s) ∧
      (∀ᶠ y in 𝓝 ((Z 0).1.1 r c), (Z (g y)).1.1 r c = y) := by
  let S : SFrame ℂ α β a ≃ₗ[ℂ] Src α β a := sEquiv
  let T : TargetSpace α β a ≃ₗ[ℂ] Tgt α β a := tEquiv
  let f := fun s => S (Z s)
  let w := S.symm (deriv f 0)
  have df : HasDerivAt f (S w) 0 := by
    rw [show S w = deriv f 0 from S.apply_symm_apply _]
    exact az.differentiableAt.hasDerivAt
  have nw : w ≠ 0 := by
    intro e
    have D := au.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 df
    rw [e,map_zero,map_zero] at D
    have one : HasDerivAt (fun s : ℂ => s) (0 : ℂ) 0 := by
      apply D.congr_of_eventuallyEq
      filter_upwards [eq] with s hs
      change s = u (S.symm (S (Z s)))
      rw [S.symm_apply_apply,hs.2]
    exact zero_ne_one (one.unique (hasDerivAt_id' (0:ℂ)))
  have dw : differential (Z 0) w = 0 := by
    have dc := (smooth_coord.differentiable one_ne_zero (f 0)).hasFDerivAt.comp_hasDerivAt 0 df
    have power : HasDerivAt (fun s : ℂ => s ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0:ℂ)
    have dz : HasDerivAt (Analytic.coord ∘ f) 0 0 := by
      have D := (power.smul_const (T V)).const_add (T (forget (Z 0)))
      rw [zero_smul] at D
      apply D.congr_of_eventuallyEq
      filter_upwards [eq] with s hs
      change T (forget (S.symm (S (Z s)))) = _
      rw [S.symm_apply_apply,hs.1,map_add,map_smul]
    apply T.injective
    rw [map_zero]
    exact (analytic_diff (Z 0) w).symm.trans (dc.unique dz)
  have h : ∃ (r : β) (c : α), w.1.1 r c ≠ 0 := by
    by_contra! empty
    exact kernel_graph fin dw nw (Matrix.ext empty)
  obtain ⟨r,c,ne⟩ := h
  let j : SrcIdx α β a := .inr (.inl (r,c))
  let l : Src α β a →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have atj : AnalyticAt ℂ (fun s => (Z s).1.1 r c) 0 := (l.analyticAt _).comp az
  have nd : deriv (fun s => (Z s).1.1 r c) 0 ≠ 0 := by
    rw [(show HasDerivAt (fun s => (Z s).1.1 r c) (w.1.1 r c) 0 from
      hasDerivAt_pi.mp df j).deriv]
    exact ne
  obtain ⟨g,_,ag,_,right,left⟩ := inverse_scalar atj nd
  exact ⟨r,c,g,nd,ag,left,right⟩

end Schubert.PenLocal

namespace Schubert.OneInput
open Filter Topology FrameMap Intrinsic Global Analytic PenSolutions PenFlag PenMember Reindex
variable {α β ι : Type} [Fintype α] [Fintype β]

/-- The parameter is analytic in a single graph entry of the solution plane.
All entries of that graph are analytic in the parameter. -/
def PlaneChart (A : ℂ → SolutionsGr ℂ α β) : Prop :=
  ∃ (p : Equiv.Perm (α ⊕ β)) (X : ℂ → Matrix β α ℂ),
    (∀ s, (A s).toSubmodule.map (Reindex.rows ℂ p).toLinearMap =
      LinearMap.range (ChartInputs.inc (X s).mulVecLin)) ∧
    (∀ r c, AnalyticAt ℂ (fun s => X s r c) 0) ∧
    ∃ (r : β) (c : α) (g : ℂ → ℂ),
      deriv (fun s => X s r c) 0 ≠ 0 ∧ AnalyticAt ℂ g (X 0 r c) ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), g (X s r c) = s) ∧
      (∀ᶠ y in 𝓝 (X 0 r c), X (g y) r c = y)

variable [Fintype ι] {a : ι → ℕ} {i : ι} {d : ℕ}

/-- At the critical solution of a simple member, the square-root parameter
can be read analytically from the unmarked solution plane alone. -/
theorem SimpleAt.plane_chart [DecidablePred (slots α β a i)]
    {x v : TgtIdx α β a → ℂ} {h : Adapted i x v} {b : ℂ} (hs : SimpleAt i x v h d b) :
    ∃ (A : ℂ → SolutionsGr ℂ α β) (W : Fin (d - 2) → ℂ → SolutionsGr ℂ α β),
      ¬ Regular (A 0).toSubmodule (planes (affineFrame i x v b)) ∧
      Signed (affineFrame i x v) b d A W ∧ PlaneChart A := by
  obtain ⟨simple,_,H,ns,_,_,A,W,eq,pow,sg⟩ := hs
  obtain ⟨p,q,Z,u,pa,az,au,right,_⟩ := pow
  have eq0 : forget (Z 0) = rearrange (affineFrame i x v b) p q := by
    simpa using right.self_of_nhds.1
  have fin : Finite {w : SFrame ℂ α β a // forget w = forget (Z 0)} := by
    rw [eq0]
    exact finite_lifts p q ((pencil_of_adapted i h).inj (some b)) simple.2.1 simple.1
  refine ⟨A,W,by rw [eq]; exact ns,sg,p,fun s => (Z s).1.1,?_,?_,?_⟩
  · intro s
    rw [pa]
    exact unpivot_graph p (Z s)
  · intro r c
    let l : Src α β a →L[ℂ] ℂ := ContinuousLinearMap.proj (.inr (.inl (r,c)))
    exact (l.analyticAt _).comp az
  · apply PenLocal.graph_inverse Z u (rearrange (velocity i v) p q) az au _ fin
    filter_upwards [right] with s hs
    exact ⟨by rw [eq0,hs.1,affine_line],hs.2⟩

/-- A genuine affine parameter on the pencil, translated to place the
member of interest at zero. The existential allows any adapted basis. -/
def AffineParam {P : Flag ℂ α β a i} (g : ℂ → Base P) : Prop :=
  ∃ (_ : DecidablePred (slots α β a i)) (x v : TgtIdx α β a → ℂ)
    (h : Adapted i x v) (b : ℂ), flagOf i x v h = P ∧
      ∀ s : ℂ, (g s).val = member i x v h (some (b+s))

/-- At every branch value, the open square chart has an analytic graph
parametrization with analytic inverse at its center. -/
theorem PencilTheorem.affine_square {P : Flag ℂ α β a i} (H : PencilTheorem P d)
    (B : Base P) (hb : B ∈ branchValues P) :
    ∃ (g : ℂ → Base P) (A : ℂ → SolutionsGr ℂ α β) (U : Set ℂ)
      (f : U → Total P),
      AffineParam g ∧ IsOpenEmbedding g ∧ g 0 = B ∧ PlaneChart A ∧
      ¬ Regular (A 0).toSubmodule (underlying B.val) ∧
      IsOpen U ∧ 0 ∈ U ∧ IsOpenEmbedding f ∧
      ∀ s : U, (f s).val = (g (s.val ^ 2), A s.val) := by
  classical
  obtain ⟨x,v,h,rfl,control⟩ := H.analytic
  obtain ⟨b,rfl,simple⟩ := all_members i x v h control B hb
  obtain ⟨A,W,ns,⟨cw,signed⟩,chart⟩ := simple.plane_chart
  let R := fun t => IsSolution (affineFrame i x v t)
  obtain ⟨U,op,h0,hs,emb⟩ := PenDisk.embed R b A W
    (signed.mono fun _ e => ⟨e.1,e.2.1,e.2.2.2⟩) (fun j => (cw j).self_of_nhds.1)
  let g := param i x v h ∘ Homeomorph.addLeft b
  have hg : IsOpenEmbedding g :=
    (PenParam.affine_open i x v h).comp (Homeomorph.addLeft b).isOpenEmbedding
  let f : U → localSpace i x v := fun s => ⟨(b+s.val^2,A s.val),hs s⟩
  refine ⟨g,A,U,intoTotal i x v h ∘ f,⟨_,x,v,h,b,rfl,fun _ => rfl⟩,hg,?_,chart,ns,op,h0,
    (intoTotal_open i x v h).comp emb,fun _ => rfl⟩
  exact congrArg (param i x v h) (add_zero b)

/-- At every branch value, the open square chart has an analytic graph
parametrization with analytic inverse at its center. -/
theorem PencilTheorem.plane_chart {P : Flag ℂ α β a i} (H : PencilTheorem P d)
    (B : Base P) (hb : B ∈ branchValues P) :
    ∃ (g : ℂ → Base P) (A : ℂ → SolutionsGr ℂ α β) (U : Set ℂ)
      (f : U → Total P),
      IsOpenEmbedding g ∧ g 0 = B ∧ PlaneChart A ∧
      ¬ Regular (A 0).toSubmodule (underlying B.val) ∧
      IsOpen U ∧ 0 ∈ U ∧ IsOpenEmbedding f ∧
      ∀ s : U, (f s).val = (g (s.val ^ 2), A s.val) := by
  obtain ⟨g,A,U,f,_,hs⟩ := H.affine_square B hb
  exact ⟨g,A,U,f,hs⟩

end Schubert.OneInput
