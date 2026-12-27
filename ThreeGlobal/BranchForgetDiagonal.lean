module

public import ThreeGlobal.BranchForgetVertical

/-!
# Rigidity depends only on the two diagonal arrow blocks

Neither the graph entries nor the extension entries occur in the
homomorphism equations from the marked packet to its quotient. Thus
varying these entries never contracts a divisor on the marked chart.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch

variable {K L T ι : Type} [Field K] [Field L] [Field T] [Algebra K L] [Algebra K T]
    {n : ℕ} {r : VectorZ ι n} {ar a : ι → Arrows n L}

namespace PacketChart

variable (g : PacketChart K r)

/-- The positions of the restriction and quotient matrices. -/
def diagonal : Set g.Slot := {k | match k with
  | .inr ⟨_, .inl _⟩ => True
  | .inr ⟨_, .inr (.inl _)⟩ => True
  | _ => False}

theorem proj_section (X : g.Graphs L) (v : ArmVertex ι n) :
    ∃ M : Matrix (Fin (armDim v)) (Fin (g.outside v)) L, g.proj X v * M = 1 := by
  let A := fromRows (0 : Matrix (g.Dom v) (g.Cod v) L) (1 : Matrix (g.Cod v) (g.Cod v) L)
  refine ⟨((g.gauge v).ofChart L * A).submatrix id (g.outIndex v), ?_⟩
  rw [proj, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Gauge.toChart _ _), Gauge.to_of, Matrix.one_mul,
    graphRows, fromCols_mul_fromRows, Matrix.mul_zero, zero_add, Matrix.one_mul]
  exact submatrix_one_equiv _

theorem stable_graph_iff (X : g.Graphs L) {v w : ArmVertex ι n}
    (M : Matrix (Fin (armDim w)) (Fin (armDim v)) L) :
    M ∈ stable (g.packet X v) (g.packet X w) ↔ g.proj X w * (M * g.inc X v) = 0 := by
  rw [← g.inc_range, ← g.proj_kernel]
  constructor
  · intro hm
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro z
    simp only [mulVecLin_apply, ← mulVec_mulVec, Matrix.zero_mulVec]
    exact hm _ ⟨z,rfl⟩
  rintro hm _ ⟨z,rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc, hm, Matrix.zero_mulVec]

theorem rigid_of_diagonal (X Y : g.Graphs L)
    (hx : preserved ar (g.packet X)) (hy : preserved a (g.packet Y))
    (h : HomZero ar ⊥ (g.packet X) (g.packet X) ⊤)
    (eq : ∀ k : g.diagonal, g.parameters Y a k.val = g.parameters X ar k.val) :
    HomZero a ⊥ (g.packet Y) (g.packet Y) ⊤ := by
  have hr (b) : g.restriction Y a b = g.restriction X ar b :=
    Matrix.ext fun i j => eq ⟨.inr ⟨b, .inl (g.inIndex _ i, g.inIndex _ j)⟩, trivial⟩
  have hq (b) : g.quotient Y a b = g.quotient X ar b :=
    Matrix.ext fun i j => eq ⟨.inr ⟨b, .inr (.inl (g.outIndex _ i, g.outIndex _ j))⟩, trivial⟩
  choose s hs using g.proj_section X
  intro Z _ _ hz
  let M := fun v => g.proj Y v * (Z v * g.inc Y v)
  have e (v) : g.proj X v * (s v * M v) = M v := by rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  have ht := g.annihilate X hx h (fun v => s v * M v) (by
    intro b
    have t := (g.stable_graph_iff Y _).mp (hz b)
    rw [deltaAt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, g.restriction_commutes hy,
      ← Matrix.mul_assoc (Z _), Matrix.mul_assoc (matrixOf _ _),
      ← Matrix.mul_assoc (g.proj Y _) (matrixOf _ _), g.quotient_commutes hy,
      Matrix.mul_assoc (g.quotient _ _ _), ← Matrix.mul_assoc (g.proj Y _),
      hr, hq, sub_eq_zero] at t
    rw [e, e]
    exact t)
  intro v
  exact (g.stable_graph_iff Y _).mpr ((e v).symm.trans (ht v))

variable [Fintype ι] [CharZero K]

/-- Any inertia element obtained by varying the graph and extension
coordinates while holding both diagonal blocks fixed is full affine
inertia. It fixes the marked packet. -/
theorem forget_vertical (q : Problem K ar r) (hr : 0 ≤ r)
    {X : g.Graphs L} (hx : preserved ar (g.packet X))
    {σ : L ≃ₐ[coordField (constants K (g.parameters X ar) g.diagonal)
      (g.parameters X ar ∘ (Subtype.val : ↥(g.diagonalᶜ) → g.Slot))] L}
    (hs : σ ∈ inertia (constants K (g.parameters X ar) g.diagonal)
      (g.parameters X ar ∘ (Subtype.val : ↥(g.diagonalᶜ) → g.Slot))) :
    ∃ f ∈ arrowInertia K ar, (∀ z : L, f.val z = σ z) ∧
      ∀ k, f.val (g.parameters X ar k) = g.parameters X ar k := by
  have hi := (g.generic_parameters q.free hr q.zero hx).1
  obtain ⟨E, _, _, i, t, et, τ, ht, eq⟩ := inertia_constants hi g.diagonal hs
  let u := i ∘ g.parameters X ar
  let a := unpack (g.recover u)
  let A := unpack (g.recover t)
  have ea : g.recover u = entries a := (entries_unpack _).symm
  have eA : g.recover t = entries A := (entries_unpack _).symm
  have free : AlgebraicIndependent K (entries a) := by
    rw [← ea, show u = _ from rfl, g.recover_map, g.recover_parameters hx]
    exact q.free.map i.injective.injOn
  have b := g.balanced_recover hr q.zero ea
  have h : HomZero A ⊥ (g.packet (g.graphs t)) (g.packet (g.graphs t)) ⊤ := by
    apply g.rigid_of_diagonal _ _ b.keep (g.preserved_recover eA) (b.rigid free)
    rw [g.parameters_recover ea, g.parameters_recover eA]
    exact et
  obtain ⟨f,hf,e⟩ := g.forget_inertia q hr hx h ht
  refine ⟨f,hf,fun z => (e z).trans (eq z),fun k => ?_⟩
  exact (e _).trans (τ.commutes (fieldEntries K (g.parameters X ar) k))

end PacketChart

end ThreePlane.Exchange
