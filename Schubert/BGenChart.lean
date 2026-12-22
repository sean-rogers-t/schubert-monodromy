module

public import Schubert.BGenAnalytic

@[expose] public section

/-! # Graph, quotient and the pencil parameter in one analytic chart -/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag PenMember OneInput Global Analytic BCut
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i}

abbrev E (α : Type) := α → ℂ
abbrev V (α β : Type) := Ambient ℂ α β

def plane {P : Flag ℂ α β a i} (z : Total P) : Submodule ℂ (V α β) := z.val.2.toSubmodule

/-- The graph inclusion, a left inverse and quotient projection. -/
structure GraphData (Y : ℂ → Total P) (n : ℕ) where
  G : ℂ → E α →L[ℂ] V α β
  Q : ℂ → V α β →L[ℂ] E β
  L : V α β →L[ℂ] E α
  ag : AnalyticAt ℂ G 0
  aq : AnalyticAt ℂ Q 0
  left : ∀ s x, L (G s x) = x
  ker : ∀ s, LinearMap.ker (Q s).toLinearMap = LinearMap.range (G s).toLinearMap
  sur : ∀ s, Function.Surjective (Q s)
  ran : ∀ᶠ s in 𝓝 0, LinearMap.range (G s).toLinearMap = plane (Y s)
  moves : n = 2 → ∃ x, Q 0 (deriv G 0 x) ≠ 0

variable {Y : ℂ → Total P} {n : ℕ}

theorem GraphData.inj (D : GraphData Y n) (s) : Function.Injective (D.G s) :=
  Function.LeftInverse.injective (D.left s)

theorem GraphData.qg (D : GraphData Y n) (s) (x) : D.Q s (D.G s x) = 0 :=
  LinearMap.mem_ker.mp ((D.ker s).symm ▸ (show D.G s x ∈ LinearMap.range (D.G s).toLinearMap
    from ⟨x,rfl⟩))

theorem GraphData.kernel (D : GraphData Y n) :
    LinearMap.ker (D.Q 0).toLinearMap = plane (Y 0) := (D.ker 0).trans D.ran.self_of_nhds

private theorem mat_an (X : ℂ → Matrix β α ℂ)
    (an : ∀ r c, AnalyticAt ℂ (fun s => X s r c) 0) (x : E α) :
    AnalyticAt ℂ (fun s => (X s).mulVecLin x) 0 := by
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum _ (fun r _ => (an j r).fun_mul analyticAt_const)

private theorem choose_graph {A : ℂ → SolutionsGr ℂ α β}
    (ha : AnalyticPlane A) (hd : n = 2 → PlaneChart A) :
    ∃ (p : Equiv.Perm (α ⊕ β)) (X : ℂ → Matrix β α ℂ),
      (∀ s, (A s).toSubmodule.map (Reindex.rows ℂ p).toLinearMap =
        LinearMap.range (ChartInputs.inc (X s).mulVecLin)) ∧
      (∀ r c, AnalyticAt ℂ (fun s => X s r c) 0) ∧
      (n = 2 → ∃ r c, deriv (fun s => X s r c) 0 ≠ 0) := by
  by_cases h : n = 2
  · obtain ⟨p,X,e,a,r,c,_,ne,_⟩ := hd h
    exact ⟨p,X,e,a,fun _ => ⟨r,c,ne⟩⟩
  obtain ⟨p,X,e,a⟩ := ha
  exact ⟨p,X,e,a,fun he => (h he).elim⟩

theorem graph_data (A : ℂ → SolutionsGr ℂ α β)
    (ha : AnalyticPlane A) (hd : n = 2 → PlaneChart A)
    (near : ∀ᶠ s in 𝓝 0, (Y s).val.2 = A s) : Nonempty (GraphData Y n) := by
  obtain ⟨p,X,hX,an,moves⟩ := choose_graph ha hd
  let e := (Reindex.rows ℂ p).toContinuousLinearEquiv
  let G : ℂ → E α →L[ℂ] V α β := fun s =>
    e.symm.toContinuousLinearMap.comp (ChartInputs.inc (X s).mulVecLin).toContinuousLinearMap
  let Q : ℂ → V α β →L[ℂ] E β := fun s =>
    (ChartInputs.project (X s).mulVecLin).toContinuousLinearMap.comp e.toContinuousLinearMap
  let L := (ContinuousLinearMap.fst ℂ (E α) (E β)).comp e.toContinuousLinearMap
  have ge (s) (x) : e (G s x) = (x,(X s).mulVecLin x) :=
    e.apply_symm_apply _
  have qe (s) (x) : Q s x = (e x).2 - (X s).mulVecLin (e x).1 := rfl
  have ag : AnalyticAt ℂ G 0 := by
    apply op_an
    intro x
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp
      ((analyticAt_const (v:=x)).prod (mat_an X an x))
  have aq : AnalyticAt ℂ Q 0 := by
    apply op_an
    intro x
    exact (analyticAt_const (v:=(e x).2)).fun_sub (mat_an X an (e x).1)
  refine ⟨G,Q,L,ag,aq,fun s x => congrArg Prod.fst (ge s x),?_,?_,?_,?_⟩
  · intro s
    ext x
    change Q s x = 0 ↔ ∃ y, G s y = x
    rw [qe,sub_eq_zero]
    constructor
    · intro eq
      exact ⟨(e x).1,e.injective ((ge s _).trans (Prod.ext rfl eq.symm))⟩
    · rintro ⟨y,rfl⟩
      rw [ge]
  · intro s y
    refine ⟨e.symm (0,y),?_⟩
    rw [qe,e.apply_symm_apply]
    simp
  · filter_upwards [near] with s h
    rw [plane,h]
    apply Submodule.map_injective_of_injective (f := (Reindex.rows ℂ p).toLinearMap)
      (Reindex.rows ℂ p).injective
    rw [hX,← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext (ge s))
  · intro hn
    obtain ⟨r,c,ne⟩ := moves hn
    let u : E α := Pi.single c 1
    refine ⟨u,fun zero => ne ?_⟩
    let a := deriv G 0 u
    have d : HasDerivAt (fun s => e (G s u)) (e a) 0 := by
      have hg := ag.differentiableAt.hasDerivAt.clm_apply (hasDerivAt_const (0:ℂ) u)
      simp only [map_zero,add_zero] at hg
      exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hg
    have fst : (e a).1 = 0 := by
      have h : HasDerivAt (fun _ : ℂ => u) (e a).1 0 := by
        apply ((ContinuousLinearMap.fst ℂ (E α) (E β)).hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
        filter_upwards with s
        exact (congrArg Prod.fst (ge s u)).symm
      exact h.unique (hasDerivAt_const _ _)
    have snd : (e a).2 = 0 := by
      change Q 0 a = 0 at zero
      rwa [qe,fst,map_zero,sub_zero] at zero
    have h : HasDerivAt (fun s => X s r c) ((e a).2 r) 0 := by
      apply ((hasDerivAt_pi.mp d.snd) r).congr_of_eventuallyEq
      filter_upwards with s
      rw [ge]
      simp [u]
    rw [h.deriv,snd]
    rfl

/-- All analytic data are in a common unmarked chart. -/
structure Disk (z : Total P) (n : ℕ) where
  Y : ℂ → Total P
  U : Set ℂ
  op : IsOpen U
  mem : 0 ∈ U
  emb : IsOpenEmbedding (U.domRestrict Y)
  atZero : Y 0 = z
  g : ℂ → Base P
  affine : AffineParam g
  param : ∀ᶠ s in 𝓝 0, projection P (Y s) = g (s^n)
  data : GraphData Y n

theorem disk_of_power {z : Total P} (h : LocalPower z n) : Nonempty (Disk z n) := by
  obtain ⟨g,A,U,h0,f,af,_,_,ha,hd,op,emb,hz,eq⟩ := h
  let Y (s : ℂ) := if h : s ∈ U then f ⟨s,h⟩ else z
  have eg : U.domRestrict Y = f := by funext x; exact dite_eq_left x.property
  have near : ∀ᶠ s in 𝓝 0, (Y s).val = (g (s^n),A s) := by
    filter_upwards [op.mem_nhds h0] with s hs
    simp only [Y,dite_eq_left hs]
    exact eq ⟨s,hs⟩
  obtain ⟨D⟩ := graph_data A ha hd (near.mono fun s h => congrArg Prod.snd h)
  exact ⟨Y,U,op,h0,by rwa [eg],by simpa only [Y,dite_eq_left h0] using hz,g,af,
    near.mono (fun s h => congrArg Prod.fst h),D⟩

end Schubert.BGen
