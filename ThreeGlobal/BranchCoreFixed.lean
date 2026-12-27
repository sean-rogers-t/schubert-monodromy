module

public import ThreeGlobal.BranchCoreVelocity

import Schubert.PenSimpleGeneric

/-!
# Derivations preserving the critical hyperplane fix its two endpoints
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {I S : Packet ι n L} {W : Submodule L (Motions ι n L)}


variable {D : Derivation K L L}

/-- Zero directions and the span of the initial and moving subspaces. -/
def stopped (I : Packet ι n L) (A : Changes ι n L) : Packet ι n L :=
  fun v => I v ⊓ LinearMap.ker (A v).mulVecLin

def swept (S : Packet ι n L) (A : Changes ι n L) : Packet ι n L :=
  fun v => S v ⊔ LinearMap.range (A v).mulVecLin

variable {A B : Changes ι n L}

theorem SplitRate.still {m : ℕ} {U : Submodule L (Fin m → L)}
    {M N : Matrix (Fin m) (Fin m) L} (s : SplitRate D U M N) {x} (h : x ∈ U) :
    M *ᵥ x = 0 ↔ D ∘ x ∈ U := by
  have e := s.along x h
  constructor
  · intro hx
    rwa [hx,sub_zero] at e
  intro hx
  have hM : M *ᵥ x ∈ U := by simpa only [sub_sub_cancel] using U.sub_mem hx e
  exact (s.inverse x).symm.trans (by rw [s.vanishes _ hM,mulVec_zero])

theorem stopped_keep (h : preserved ar I) (s : ∀ v, SplitRate D (I v) (A v) (B v))
    (zero : ∀ b x, x ∈ I (armSource b) → speed D ar b *ᵥ x = 0) :
    preserved ar (stopped I A) := by
  intro b x hx
  refine ⟨h b x hx.1, ((s _).still (h b x hx.1)).mpr ?_⟩
  rw [derivative_mulVec, show (matrixOf ar b).map D *ᵥ x = 0 from zero _ x hx.1,add_zero]
  exact h b _ (((s _).still hx.1).mp hx.2)

theorem swept_keep (h : preserved ar S) (s : ∀ v, SplitRate D (S v) (A v) (B v))
    (land : ∀ b x, speed D ar b *ᵥ x ∈ S (armTarget b)) :
    preserved ar (swept S A) := by
  intro b z hz
  obtain ⟨x,hx,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [mulVec_add]
  apply Submodule.add_mem _ (Submodule.mem_sup_left (h b x hx))
  let u := B (armSource b) *ᵥ (A (armSource b) *ᵥ y)
  have hu : u ∈ S (armSource b) := (s _).lands _
  have a := (s _).along _ (h b u hu)
  have c := h b _ ((s _).along _ hu)
  rw [derivative_mulVec] at a
  rw [mulVec_sub] at c
  have eq := (S _).sub_mem ((S _).sub_mem a (land b u)) c
  change _ - (matrixOf ar b).map D *ᵥ u - _ ∈ _ at eq
  rw [add_sub_right_comm,add_sub_cancel_right,sub_sub_sub_cancel_left] at eq
  refine Submodule.mem_sup.mpr ⟨_,eq,_,⟨matrixOf ar b *ᵥ u,rfl⟩,?_⟩
  simp only [mulVecLin_apply,sub_add_cancel,u,(s _).inverse]

theorem Core.low_fixed (c : Core ar W I S)
    (fixed : ∀ M ∈ W, rate D M ∈ W)
    (zero : ∀ b x, x ∈ I (armSource b) → speed D ar b *ᵥ x = 0) :
    ∀ v x, x ∈ I v → D ∘ x ∈ I v := by
  choose A B s using fun v => split_rate_exists D (I v)
  have sub : I ≤ stopped I A := by
    apply c.low _ (stopped_keep c.left s zero)
    intro N hn
    let M : Motions ι n L := fun b => N b * B (armSource b)
    have kill (b) (x) (hx : x ∈ I (armSource b)) : M b *ᵥ x = 0 := by
      unfold M
      rw [← mulVec_mulVec,(s _).vanishes _ hx,mulVec_zero]
    have hm : M ∈ W := c.inside M (fun b x hx => by
      rw [kill _ x hx]
      exact Submodule.zero_mem _)
    suffices N + rate D M ∈ W from (show N + rate D M - rate D M = N from
      add_sub_cancel_right _ _) ▸ W.sub_mem this (fixed _ hm)
    apply c.inside
    intro b x hx
    have hz := derivative_mulVec D (M b) x
    rw [kill _ _ hx,show D ∘ (0 : Fin _ → L) = 0 from funext (fun _ => map_zero D)] at hz
    have he := kill b _ ((s _).along _ hx)
    rw [mulVec_sub,sub_eq_zero] at he
    rw [he] at hz
    have ha : x - B (armSource b) *ᵥ A (armSource b) *ᵥ x ∈ stopped I A (armSource b) := by
      refine ⟨(I _).sub_mem hx ((s _).lands _),?_⟩
      change A (armSource b) *ᵥ _ = 0
      rw [mulVec_sub,(s _).inverse,sub_self]
    have e : N b *ᵥ (x - B (armSource b) *ᵥ A (armSource b) *ᵥ x) = 0 := hn b _ ha
    rw [mulVec_sub,sub_eq_zero,mulVec_mulVec] at e
    rw [Pi.add_apply,add_mulVec,e]
    exact hz ▸ Submodule.zero_mem (S _)
  exact fun v x hx => ((s v).still hx).mp (sub v hx).2

theorem Core.high_fixed (c : Core ar W I S)
    (fixed : ∀ M ∈ W, rate D M ∈ W)
    (land : ∀ b x, speed D ar b *ᵥ x ∈ S (armTarget b)) :
    ∀ v x, x ∈ S v → D ∘ x ∈ S v := by
  choose A B s using fun v => split_rate_exists D (S v)
  have sub : swept S A ≤ S := by
    apply c.high _ (swept_keep c.right s land)
    intro N hn
    let M : Motions ι n L := fun b => B (armTarget b) * N b
    have lands (b) (x) : M b *ᵥ x ∈ S (armTarget b) := by
      unfold M
      rw [← mulVec_mulVec]
      exact (s _).lands _
    have hm : M ∈ W := c.inside M (fun b x _ => lands b x)
    suffices N - rate D M ∈ W from (show N - rate D M + rate D M = N from
      sub_add_cancel _ _) ▸ W.add_mem this (fixed _ hm)
    apply c.inside
    intro b x _
    have h := (s _).along _ (lands b x)
    rw [derivative_mulVec,add_comm,add_sub_right_comm] at h
    have e := (S _).sub_mem h (lands b (D ∘ x))
    rw [add_sub_cancel_right] at e
    obtain ⟨a,ha,_,⟨y,rfl⟩,eq⟩ := Submodule.mem_sup.mp (hn b x Submodule.mem_top)
    rw [Pi.sub_apply,sub_mulVec,rate]
    have a' : N b *ᵥ x - A (armTarget b) *ᵥ (M b *ᵥ x) ∈ S (armTarget b) := by
      unfold M
      rw [← mulVec_mulVec,← eq,mulVecLin_apply,mulVec_add,(s _).vanishes a ha,
        zero_add,(s _).inverse,add_sub_cancel_right]
      exact ha
    simpa only [sub_sub_sub_cancel_right] using (S _).sub_mem a' e
  intro v x hx
  have v' : A v *ᵥ x ∈ S v := sub v (Submodule.mem_sup_right ⟨x,rfl⟩)
  simpa only [sub_add_cancel] using (S v).add_mem ((s _).along _ hx) v'

end Branch

end ThreePlane.Exchange
