module

public import Schubert.EtaleTestVertical

@[expose] public section

/-!
# A moving mark over the dual numbers

If one of the lines lies in a larger intersection, it can move while
all other data, including the solution plane, stay fixed. We explicitly
construct the extra mark and verify its admissibility and nonconstancy.
-/

noncomputable section
namespace Schubert.Witness
open Descent Global Module DualNumber

universe u
variable {K α β ι : Type u} [Field K]

theorem dual_line_through (x : (α → K[ε]) × (β → K[ε]))
    (hx : mapAmbient (dual K).toRingHom x ≠ 0) :
    ∃ g : ((α → K[ε]) × (β → K[ε])) →ₗ[K[ε]] K[ε], g x = 1 := by
  have hn : ∃ f : ((α → K[ε]) × (β → K[ε])) →ₗ[K[ε]] K[ε], dual K (f x) ≠ 0 := by
    by_contra! bad
    apply hx
    apply Prod.ext
    · exact funext fun i => bad ((LinearMap.proj i).comp (LinearMap.fst _ _ _))
    · exact funext fun i => bad ((LinearMap.proj i).comp (LinearMap.snd _ _ _))
  obtain ⟨f,hf⟩ := hn
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv'.mp (detects_units (dual K) dual_nil _ hf)
  exact ⟨t • f,ht⟩

theorem second_weight (r : K[ε]) (s : K) :
    TrivSqZeroExt.snd (r * algebraMap K K[ε] s) = TrivSqZeroExt.snd r * s := by
  rw [DualNumber.snd_mul]
  change _ * 0 + _ = _
  rw [mul_zero,zero_add]
  rfl

theorem dual_component {r : K[ε]} {x y : K}
    (h : r * algebraMap K K[ε] x = algebraMap K K[ε] x + ε * algebraMap K K[ε] y) :
    TrivSqZeroExt.snd r * x = y := by
  have eq := congrArg TrivSqZeroExt.snd h
  rw [TrivSqZeroExt.snd_add,second_weight,second_weight,snd_eps,one_mul] at eq
  change _ = (0 : K) + y at eq
  exact eq.trans (zero_add _)

variable [Fintype α] [Fintype β] {m n : ℕ}

theorem dual_drop (L : Plane K α β n) :
    mapPlane (dual K).toRingHom (mapPlane (algebraMap K K[ε]) L) = L := by
  rw [← mapPlane_comp,show (dual K).toRingHom.comp (algebraMap K K[ε]) = RingHom.id K from
    RingHom.ext (fun r => (dual K).commutes r),mapPlane_id]

theorem move_line (dim : 0 < Fintype.card α + Fintype.card β)
    (H : Plane K α β m) (P : Plane K α β n) (L : Line K α β)
    (sub : L.toSubmodule ≤ H.toSubmodule ⊓ P.toSubmodule)
    (bad : finrank K (H.toSubmodule ⊓ P.toSubmodule : Submodule K _) ≠ 1) :
    ∃ M : Line K[ε] α β, M.toSubmodule ≤
      (mapPlane (algebraMap K K[ε]) H).toSubmodule ⊓ (mapPlane (algebraMap K K[ε]) P).toSubmodule ∧
      mapPlane (dual K).toRingHom M = L ∧ M ≠ mapPlane (algebraMap K K[ε]) L := by
  obtain ⟨u,hu⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K L.toSubmodule by rw [line_dim dim]; exact Nat.zero_lt_one)
  let x := u.val
  have hx : x ≠ 0 := fun h => hu (Subtype.ext h)
  have hsub : ¬ H.toSubmodule ⊓ P.toSubmodule ≤ L.toSubmodule := by
    intro rev
    apply bad
    rw [le_antisymm rev sub,line_dim dim]
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp hsub
  let c := mapAmbient (α:=α) (β:=β) (algebraMap K K[ε])
  let d := mapAmbient (α:=α) (β:=β) (dual K).toRingHom
  let v := c x + (ε : K[ε]) • c y
  have dx : d (c x) = x := rfl
  have dv : d v = x := by
    apply Prod.ext <;> funext i <;>
      simp [d,v,c,mapAmbient,smul_eq_mul]
  obtain ⟨g,hg⟩ := dual_line_through v (fun h => hx (dv.symm.trans h))
  obtain ⟨M,hm⟩ := line_span v g hg
  have inside {j} (Q : Plane K α β j) (qx : x ∈ Q.toSubmodule) (qy : y ∈ Q.toSubmodule) :
      M.toSubmodule ≤ (mapPlane (algebraMap K K[ε]) Q).toSubmodule := by
    rw [hm,Submodule.span_le,Set.singleton_subset_iff]
    let N := (mapPlane (algebraMap K K[ε]) Q).toSubmodule
    exact N.add_mem (Submodule.subset_span ⟨x,qx,rfl⟩) (N.smul_mem _ (Submodule.subset_span ⟨y,qy,rfl⟩))
  have vm : v ∈ M.toSubmodule := by rw [hm]; exact Submodule.subset_span (Set.mem_singleton _)
  refine ⟨M,le_inf (inside H (sub u.property).1 hy.1) (inside P (sub u.property).2 hy.2),?_,?_⟩
  · apply Grassmannian.ext
    have mem : x ∈ (mapPlane (dual K).toRingHom M).toSubmodule :=
      Submodule.subset_span ⟨v,vm,dv⟩
    exact (eq_span_singleton_of_mem_of_finrank_eq_one (line_dim dim _) mem hx).trans
      (eq_span_singleton_of_mem_of_finrank_eq_one (line_dim dim _) u.property hx).symm
  · intro eq
    obtain ⟨f,hf⟩ := dual_line_through (c x) (fun h => hx (dx.symm.trans h))
    have e := line_eq_span (dual K) (detects_units (dual K) dual_nil) dim
      (mapPlane (algebraMap K K[ε]) L) (c x) (Submodule.subset_span ⟨x,u.property,rfl⟩) f hf
    rw [eq,e,Submodule.mem_span_singleton] at vm
    obtain ⟨r,hr⟩ := vm
    have ry : TrivSqZeroExt.snd r • x = y := by
      apply Prod.ext
      · exact funext fun i => dual_component (congrFun (congrArg Prod.fst hr) i)
      · exact funext fun i => dual_component (congrFun (congrArg Prod.snd hr) i)
    apply ny
    rw [← ry]
    exact L.toSubmodule.smul_mem _ u.property

end Schubert.Witness
