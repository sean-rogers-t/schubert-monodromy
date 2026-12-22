module

public import Schubert.PlaneMotion
public import Schubert.IntrinsicVelocity
public import Schubert.IntrinsicGraph
public import Schubert.Ramification

@[expose] public section

/-! # Recovering an arbitrary critical plane

The competing plane need not project isomorphically to the first summand.
Every functional annihilating it induces motions that vanish on its marks.
The generic conormal test then puts all distinguished marks in this plane.
-/

noncomputable section
namespace Schubert.Intrinsic
open Matrix Module FrameMap FrameInputs ChartInputs Augmented

variable {K E α β ι : Type*} [Field K] [Field E] {d : ι → ℕ}

theorem displace_frame (y : Target K α β d) (φ : Ambient K α β →ₗ[K] K)
    (b : ι → β → K) (i : ι) (c) :
    frame (displace y φ b) i c = (0, φ (frame y i c) • b i) := by
  rcases c with ⟨a,t⟩
  rw [frame_apply, displace_mulVec]
  have he : frame y i (a,t) = a • (y.2.1 i, y.1 i) +
      (y.2.2.1 i *ᵥ t,y.2.2.2 i *ᵥ t) := rfl
  rw [he, map_add, map_smul, add_smul,smul_eq_mul,← smul_smul]
  refine Prod.ext ?_ rfl
  simp [displace]

theorem displace_allowed (H : Submodule K (Ambient K α β)) (y : Target K α β d)
    (φ : Ambient K α β →ₗ[K] K) (van : H ≤ LinearMap.ker φ) (b : ι → β → K) :
    displace y φ b ∈ allowed H y := by
  refine ⟨0, fun i c hm => ?_⟩
  rw [displace_frame,LinearMap.mem_ker.mp (van hm),zero_smul,LinearMap.zero_apply,sub_zero]
  exact Submodule.zero_mem _

variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {a : ι → ℕ}

theorem recover (e : (ι × β) ≃ Out α β ι a) (z : SFrame K α β a)
    (H : Submodule K (Ambient K α β)) (dim : finrank K H = Fintype.card α)
    (incl : allowed H (forget z) ≤ LinearMap.range (differential z))
    (spans : LinearMap.range (Stacked.marks z.2.1 Finset.univ) = ⊤)
    (y : ι × β → K) (live : ∀ i, (fun r => y (i,r)) ≠ 0)
    (hl : y ᵥ* raw e z.2.1 z.2.2.2 = 0) : H = graph z := by
  have mem (i : ι) : inc z.1.1.mulVecLin (z.2.1 i) ∈ H := by
    by_contra h
    obtain ⟨φ,hφ,van⟩ := Submodule.exists_le_ker_of_notMem h
    exact hφ (test_detects e z y live hl φ (fun b =>
      incl (displace_allowed H (forget z) φ van b)) i)
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u,rfl⟩
    obtain ⟨c,rfl⟩ := LinearMap.range_eq_top.mp spans u
    rw [Stacked.marks, Fintype.linearCombination_apply, map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact H.smul_mem _ (mem j)
  · rw [dim, graph, LinearMap.finrank_range_of_inj (inc_injective _),finrank_pi]

variable {k : Type*} [Field k] [Algebra k K] [CharZero K] [Algebra K E] [DecidableEq α]
  {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- The test is intrinsic, with no coordinates or chosen lines on H. -/
theorem unique_plane (h : Survives k e z)
    (H : Submodule E (Ambient E α β)) (dim : finrank E H = Fintype.card α)
    (crit : ¬ Regular H (planes (mapTarget E (forget z)))) :
    H = graph (mapSource E z) := by
  have alg := algebraic_of_finite_fiber z h.prime h.geometric
  have incl := compare e z h.prime alg H (fun eq => crit (allowed_top_regular H _ eq))
  rw [← map_forget] at incl
  obtain ⟨_,_,_,spans,y,_,live,hl⟩ := h.local_data
  let φ := algebraMap K E
  refine recover e _ H dim incl (map_spans φ _ spans) (φ ∘ y) ?_ ?_
  · intro i
    obtain ⟨r,hr⟩ := Function.ne_iff.mp (live i)
    exact Function.ne_iff.mpr ⟨r,(map_ne_zero_iff φ φ.injective).mpr hr⟩
  · have raw' : raw e (mapSource E z).2.1 (mapSource E z).2.2.2 =
        (raw e z.2.1 z.2.2.2).map φ := by
      ext p j
      simp only [raw, of_apply, map_apply]
      cases e j <;> simp only [apply_ite φ, map_zero] <;> rfl
    rw [raw']
    funext j
    rw [← φ.map_vecMul, hl, Pi.zero_apply, map_zero, Pi.zero_apply]

end Schubert.Intrinsic
