module

public import Schubert.UnframedBranchGauge

@[expose] public section

/-!
# Recovering the canonical tuple from the subspaces

The gauge change preserves the input subspaces. Once the solution graph
is known, the prescribed pivots give a left inverse for each canonical
frame. The inputs and graph therefore determine every normalized slot.
-/

noncomputable section
namespace Schubert.BranchChart
open FrameMap Intrinsic Matrix Module Augmented Framed MvPolynomial

variable {k K E α β ι : Type*} [Field k] [Field K] [Algebra k K] [Field E]
  [Fintype β] {a : ι → ℕ}

variable {z w : SFrame K α β a} {p : ι → α} {q : Pivots β a}


open FrameInputs ChartInputs

variable [Fintype α]

theorem first_frame (z : SFrame K α β a) (i : ι) (t : K) (x : Tails β a i → K) :
    (frame (forget z) i (t,x)).1 = t • z.2.1 i + z.2.2.1 i *ᵥ (x + t • z.1.2 i) := by
  change t • w0 z i + z.2.2.1 i *ᵥ x = _
  rw [w0,smul_add,mulVec_add,mulVec_smul]
  ac_rfl

theorem Gauge.combo (g : Gauge z w p q) (i : ι) (t : K) (x : Tails β a i → K) :
    let v := x + t • z.1.2 i
    frame (forget z) i (t,x) =
      frame (forget w) i (t * z.2.1 i (p i) + z.2.2.1 i (p i) ⬝ᵥ v, block z q i *ᵥ v) := by
  intro v
  have fst : (frame (forget z) i (t,x)).1 =
      (frame (forget w) i (t * z.2.1 i (p i) + z.2.2.1 i (p i) ⬝ᵥ v, block z q i *ᵥ v)).1 := by
    rw [first_frame,first_frame,g.zero,Pi.zero_apply,smul_zero,add_zero]
    conv_lhs => rw [g.mark_eq i,g.lift_eq i,add_mulVec,← mulVec_mulVec,vecMulVec_mulVec,smul_smul]
    rw [add_smul]
    funext r
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul, show ∀ t v : K, MulOpposite.op t • v = v * t from fun _ _ => rfl, v]
    ring
  have proj : project z.1.1.mulVecLin (frame (forget z) i (t,x)) =
      project w.1.1.mulVecLin (frame (forget w) i
        (t * z.2.1 i (p i) + z.2.2.1 i (p i) ⬝ᵥ v, block z q i *ᵥ v)) := by
    rw [project_frame,project_frame,g.zero,Pi.zero_apply,smul_zero,add_zero,g.tail_eq i,
      ← mulVec_mulVec]
  refine Prod.ext fst ?_
  change _ - z.1.1.mulVecLin (frame (forget z) i (t,x)).1 =
    _ - w.1.1.mulVecLin _ at proj
  rw [g.graph,fst] at proj
  exact sub_left_injective proj

theorem Gauge.same_planes (g : Gauge z w p q) :
    planes (forget z) = planes (forget w) := by
  funext i
  apply le_antisymm
  · rintro _ ⟨⟨t,x⟩,rfl⟩
    exact ⟨_,(g.combo i t x).symm⟩
  · rintro _ ⟨⟨t,x⟩,rfl⟩
    let v := (block z q i)⁻¹ *ᵥ x
    let s := (t - z.2.2.1 i (p i) ⬝ᵥ v) / z.2.1 i (p i)
    refine ⟨(s,v - s • z.1.2 i),?_⟩
    have hv : block z q i *ᵥ v = x := by
      rw [show block z q i *ᵥ v = block z q i *ᵥ ((block z q i)⁻¹ *ᵥ x) from rfl,
        mulVec_mulVec, Matrix.mul_nonsing_inv _ (g.det i),one_mulVec]
    rw [g.combo]
    dsimp only
    rw [sub_add_cancel,hv,show s * z.2.1 i (p i) = _ from div_mul_cancel₀ _ (g.scale i),
      sub_add_cancel]

def read (A : Matrix β α K) (p : ι → α) (q : Pivots β a) (i : ι)
    (x : Ambient K α β) : K × (Tails β a i → K) :=
  (x.1 (p i),fun j => project A.mulVecLin x (q i j))

theorem Canonical.read_frame (g : Canonical w p q) (i : ι) (u : K × (Tails β a i → K)) :
    read w.1.1 p q i (frame (forget w) i u) = u := by
  rcases u with ⟨t,x⟩
  apply Prod.ext
  · change (frame (forget w) i (t,x)).1 (p i) = t
    rw [first_frame,Pi.add_apply,Pi.smul_apply,g.mark,smul_eq_mul,mul_one]
    change t + w.2.2.1 i (p i) ⬝ᵥ _ = _
    rw [g.lift,zero_dotProduct,add_zero]
  · funext j
    change project w.1.1.mulVecLin (frame (forget w) i (t,x)) (q i j) = x j
    rw [project_frame,g.zero,Pi.zero_apply,smul_zero,add_zero]
    change (block w q i *ᵥ x) j = x j
    rw [g.tail,one_mulVec]

theorem graph_matrix (e : graph z = graph w) : z.1.1 = w.1.1 := by
  classical
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  have mem : inc z.1.1.mulVecLin x ∈ graph w := by
    rw [← e]
    exact ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := mem
  have eq : u = x := congrArg Prod.fst hu
  subst u
  exact (congrArg Prod.snd hu).symm

theorem Canonical.unique (c : Canonical z p q) (d : Canonical w p q)
    (hg : graph z = graph w) (hp : planes (forget z) = planes (forget w)) : z = w := by
  classical
  have eq := graph_matrix hg
  have same (i : ι) (u : K × (Tails β a i → K)) : frame (forget z) i u = frame (forget w) i u := by
    have mem : frame (forget z) i u ∈ planes (forget w) i := by
      rw [← hp]
      exact ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := mem
    have e := congrArg (read w.1.1 p q i) hv
    rw [d.read_frame,← eq,c.read_frame] at e
    exact e ▸ hv.symm
  refine Prod.ext (Prod.ext eq (c.zero.trans d.zero.symm))
    (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · have t := congrArg Prod.fst (same i (1,0))
    simpa only [first_frame,c.zero,d.zero,one_smul,Pi.zero_apply,add_zero,mulVec_zero] using t
  · apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    have t := congrArg Prod.fst (same i (0,x))
    simpa only [first_frame,zero_smul,zero_add,add_zero,mulVecLin_apply] using t
  · apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    have t := congrArg (project z.1.1.mulVecLin) (same i (0,x))
    rw [project_frame,eq,project_frame,zero_smul,zero_smul,add_zero] at t
    exact t

end Schubert.BranchChart
