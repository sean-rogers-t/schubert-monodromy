module

public import ThreeGlobal.ExchangeGaugeEquality

/-!
# The rectangular differential in intersection and exterior coordinates

Arbitrary vertexwise lifts are available. Surjectivity on the
rectangle is equivalent to solvability of the ambient equations
modulo arrows carrying the intersection into the sum.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {s t : ArmVertex ι n → ℕ}

structure Exterior (ar : ι → Arrows n L) (H P : Packet ι n L)
    (A : Family s L) (D : Family t L) where
  inc : VertexMaps s armDim L
  proj : VertexMaps armDim t L
  back : VertexMaps armDim s L
  lift : VertexMaps t armDim L
  first : ∀ v, back v * inc v = 1
  second : ∀ v, proj v * lift v = 1
  range : ∀ v, (inc v).mulVecLin.range = (H ⊓ P) v
  ker : ∀ v, (proj v).mulVecLin.ker = (H ⊔ P) v
  inner : ∀ a, matrixOf ar a * inc (armSource a) = inc (armTarget a) * A a
  outer : ∀ a, proj (armTarget a) * matrixOf ar a = D a * proj (armSource a)

namespace Exterior

variable {A : Family s L} {D : Family t L} (g : Exterior ar H P A D)

theorem carries_iff {v w : ArmVertex ι n} (M : Matrix (Fin (armDim w)) (Fin (armDim v)) L) :
    M ∈ stable ((H ⊓ P) v) ((H ⊔ P) w) ↔ g.proj w * (M * g.inc v) = 0 := by
  rw [← g.range,← g.ker]
  constructor
  · intro hm
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro z
    simp only [mulVecLin_apply,← mulVec_mulVec,Matrix.zero_mulVec]
    exact hm _ ⟨z,rfl⟩
  rintro hm _ ⟨z,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
    mulVec_mulVec,Matrix.mul_assoc,hm,Matrix.zero_mulVec]

def read (X : Changes ι n L) : VertexMaps s t L :=
  fun v => g.proj v * (X v * g.inc v)

theorem differential (X : Changes ι n L) (a : ArmArrow ι n) :
    g.proj (armTarget a) * (deltaAt ar X a * g.inc (armSource a)) =
      Obstruction.delta A D (g.read X) a := by
  rw [deltaAt,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,g.inner,
    ← Matrix.mul_assoc (X _),Matrix.mul_assoc (matrixOf _ _),
    ← Matrix.mul_assoc (g.proj _) (matrixOf _ _),g.outer,
    Matrix.mul_assoc (D _),← Matrix.mul_assoc (g.proj _),delta_apply]
  rfl

include g

theorem onto (h : Solves ar ⊥ (H ⊓ P) (H ⊔ P) ⊤) :
    Function.Surjective (Obstruction.delta A D) := by
  intro M
  let N : Motions ι n L := fun a => g.lift (armTarget a) * M a * g.back (armSource a)
  obtain ⟨X,_,_,he⟩ := h N (fun a x hx => by
    change x = 0 at hx
    rw [hx,Matrix.mulVec_zero]
    exact Submodule.zero_mem _) (fun _ _ _ => Submodule.mem_top)
  refine ⟨g.read X,?_⟩
  funext a
  have eq := (g.carries_iff _).mp (he a)
  rw [Matrix.sub_mul,Matrix.mul_sub,g.differential,sub_eq_zero] at eq
  rw [← eq]
  unfold N
  rw [Matrix.mul_assoc _ (g.back _),g.first,Matrix.mul_one,← Matrix.mul_assoc,g.second,
    Matrix.one_mul]

theorem solves (h : Function.Surjective (Obstruction.delta A D)) :
    Solves ar ⊥ (H ⊓ P) (H ⊔ P) ⊤ := by
  intro N _ _
  obtain ⟨X,hx⟩ := h (fun a => g.proj (armTarget a) * (N a * g.inc (armSource a)))
  let Y : Changes ι n L := fun v => g.lift v * X v * g.back v
  have yr : g.read Y = X := by
    funext v
    unfold read Y
    rw [Matrix.mul_assoc _ (g.back _),g.first,Matrix.mul_one,← Matrix.mul_assoc,g.second,
      Matrix.one_mul]
  refine ⟨Y,?_,fun _ _ _ => Submodule.mem_top,fun a => (g.carries_iff _).mpr ?_⟩
  · intro v x hv
    change x = 0 at hv
    rw [hv,Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  rw [Matrix.sub_mul,Matrix.mul_sub,g.differential,yr,hx,sub_self]

end Exterior

end ThreePlane.Exchange
