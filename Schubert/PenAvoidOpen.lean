module

public import Schubert.PenAvoid
public import Schubert.PenAvoidSpread
public import Schubert.PenAvoidRank
public import Schubert.HeightOneFrames

@[expose] public section

/-! # Generic pencils in a prescribed open of the input scheme -/

noncomputable section
namespace Schubert.PenAvoid
open AlgebraicGeometry MvPolynomial FrameMap FrameInputs Relative Intrinsic Elimination

universe u
variable {k J α β ι : Type u} [Field k]

/-- At infinity, the inverse image of any nonempty principal open
contains a nonempty principal open of the pencil parameters. -/
theorem infty_open (e : J → Prop) [DecidablePred e] (p : MvPolynomial J k) (hp : p ≠ 0) :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : J → K),
        aeval (Sum.elim x v) R = aeval (infty e x v) p := by
  let f : J → J ⊕ J := fun j => if e j then .inr j else .inl j
  have hf : Function.LeftInverse (Sum.elim id id) f := by
    intro j
    simp [f,apply_ite]
  refine ⟨rename f p,fun he => hp (rename_injective f hf.injective
    (he.trans (map_zero _).symm)),?_⟩
  intro K _ _ x v
  have eq : infty e x v = Sum.elim x v ∘ f := by
    funext j
    by_cases h : e j <;> simp [infty,f,h]
  rw [eq,aeval_rename]

variable [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- Any scheme open containing all points of codimension at most one
contains the entire generic pencil. All of its frames have full rank. -/
theorem avoid_open (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (U : (Base k α β a).Opens)
    (hU : ∀ b : Base k α β a, Order.coheight b ≤ 1 → b ∈ U)
    (e : TgtIdx α β a → Prop) [DecidablePred e] :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : TgtIdx α β a → K),
        aeval (Sum.elim x v) R ≠ 0 →
        (∀ t : K, FrameIn U (affine e x v t)) ∧ FrameIn U (infty e x v) := by
  let F := {p : MvPolynomial (TgtIdx α β a) k |
    ∀ (E : Type u) [Field E] [Algebra k E] (z : TgtIdx α β a → E),
      aeval z p ≠ 0 → FrameIn U z}
  have h (E : Type u) [Field E] [Algebra k E] (y : TgtIdx α β a → E)
      (hy : Principal k y) : ∃ p ∈ F, aeval y p ≠ 0 := by
    let Y := (tEquiv (a := a)).symm y
    have hi : Principal k (tEquiv (a := a) Y) := by
      unfold Y
      rwa [LinearEquiv.apply_symm_apply]
    have inj := principal_frame_injective hk pos hm Y hi
    obtain ⟨p,hp,hf⟩ := spread hk U y ⟨inj,hU _ (principal_coheight k Y inj hi)⟩
    exact ⟨p,hf,hp⟩
  obtain ⟨R,hR,hg⟩ := avoid e F h
  refine ⟨R,hR,?_⟩
  intro K _ _ x v hn
  obtain ⟨good,p,hp,hv⟩ := hg K x v hn
  refine ⟨fun t => ?_,hp K _ hv⟩
  obtain ⟨q,hq,ht⟩ := good t
  exact hq K _ ht

end Schubert.PenAvoid
