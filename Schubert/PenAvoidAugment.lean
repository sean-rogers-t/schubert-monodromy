module

public import Schubert.PenAvoidChart

@[expose] public section

/-! # The pencil parameter supplies exactly the missing tangent direction -/

noncomputable section
namespace Schubert.PenAvoid
open FrameMap Reindex Module

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

def CoversTangents (e : TgtIdx α β a → Prop) [DecidablePred e]
    (x v : TgtIdx α β a → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (TgtIdx α β a)) (t : ℂ) (z : SFrame ℂ α β a),
    values z = affine e x v t ∘ σ →
    ∀ u : Target ℂ α β (fun i => Fintype.card β - a i),
      ∃ (w : SFrame ℂ α β a) (s : ℂ),
        differential z w = u + s • (tEquiv (a := a)).symm
          (fun j => if e (σ j) then v (σ j) else 0)

omit [Fintype ι] in
theorem covers_chart (e : TgtIdx α β a → Prop) [DecidablePred e]
    {x v : TgtIdx α β a → ℂ} (h : CoversTangents e x v)
    (t : ℂ) (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
    (z : SFrame ℂ α β a)
    (hz : forget z = rearrange ((tEquiv (a := a)).symm (affine e x v t)) p q) :
    ∀ u : Target ℂ α β (fun i => Fintype.card β - a i),
      ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w =
        u + s • rearrange ((tEquiv (a := a)).symm (fun j => if e j then v j else 0)) p q := by
  have hv : values z = affine e x v t ∘ permute (a := a) p q := by
    rw [values,hz,permute_target,LinearEquiv.apply_symm_apply]
  have eq : rearrange ((tEquiv (a := a)).symm (fun j => if e j then v j else 0)) p q =
      (tEquiv (a := a)).symm (fun j => if e (permute (a := a) p q j)
        then v (permute (a := a) p q j) else 0) := by
    apply (tEquiv (a := a)).injective
    rw [permute_target,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  rw [eq]
  exact h _ t z hv

theorem kernel_one (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (z : SFrame ℂ α β a) (V : Target ℂ α β (fun i => Fintype.card β - a i))
    (miss : V ∉ LinearMap.range (differential z))
    (aug : ∀ u, ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w = u + s • V) :
    finrank ℂ (LinearMap.ker (differential z)) = 1 := by
  classical
  have span : LinearMap.range (differential z) ⊔ Submodule.span ℂ {V} = ⊤ := by
    apply top_unique
    intro u _
    obtain ⟨w,s,hw⟩ := aug u
    exact Submodule.mem_sup.mpr ⟨_,⟨w,rfl⟩,_,Submodule.mem_span_singleton.mpr ⟨-s,rfl⟩,
      by rw [hw,neg_smul,add_neg_cancel_right]⟩
  have one := Submodule.finrank_sup_span_singleton miss
  rw [span,finrank_top] at one
  obtain ⟨eq⟩ := Augmented.exists_equiv a cap total
  have dim := (sourceChange eq z).finrank_eq.trans (targetChange z).finrank_eq.symm
  have count := (differential z).finrank_range_add_finrank_ker
  rw [dim,one] at count
  exact Nat.add_left_cancel count

end Schubert.PenAvoid
