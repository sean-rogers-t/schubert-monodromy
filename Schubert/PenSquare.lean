module

public import Schubert.PenExhaust
public import Schubert.PenCurvePlane

@[expose] public section

/-! # Exactly two local sheets at the unique critical solution

The analytic coordinate yields an exponent n ≥ 2. The d−2 ordinary
sections persist and are separated in the Grassmannian. Rotating a small
nonzero local parameter by the n-th roots of unity therefore gives n+d−2
distinct solutions of one input. No fiber has more than d solutions.
Counting once again, including at the center, proves exhaustion.
-/

noncomputable section
namespace Schubert.PenSolutions
open FrameMap Intrinsic FrameInputs Global Reindex Analytic Module Topology Filter

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}
    (Y : ℂ → TargetSpace α β a) (b : ℂ) (d : ℕ)

/-- The actual solution sets on this local coordinate, including the
branch value. All assertions about continuity are on a neighborhood. -/
def Signed (A : ℂ → SolutionsGr ℂ α β) (W : Fin (d-2) → ℂ → SolutionsGr ℂ α β) : Prop :=
  (∀ i, ∀ᶠ t in 𝓝 b, ContinuousAt (W i) t ∧ IsSolution (Y t) (W i t)) ∧
  ∀ᶠ s in 𝓝 (0:ℂ), ContinuousAt A s ∧ (s ≠ 0 → A s ≠ A (-s)) ∧
    Function.Injective (fun i => W i (b+s^2)) ∧ (∀ i, A s ≠ W i (b+s^2)) ∧
    (∀ x : SolutionsGr ℂ α β, IsSolution (Y (b+s^2)) x ↔
      x = A s ∨ x = A (-s) ∨ ∃ i, x = W i (b+s^2))

variable [Fintype ι]

def SimpleGerm (P : SolutionsGr ℂ α β) : Prop :=
  2 ≤ d ∧ ∃ (A : ℂ → SolutionsGr ℂ α β) (W : Fin (d-2) → ℂ → SolutionsGr ℂ α β),
    A 0 = P ∧ Power Y b A 2 ∧ Signed Y b d A W

theorem square (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (cont : Continuous Y)
    (inj : ∀ t i, Function.Injective (frame (Y t) i)) (lines : ∀ t, Lines (Y t))
    (num : ∀ t, Finite (Solutions (Fintype.card α) (planes (Y t))) ∧
      Nat.card (Solutions (Fintype.card α) (planes (Y t))) ≤ d)
    (size : Nat.card (Solutions (Fintype.card α) (planes (Y b))) + 1 = d)
    (H : Solutions (Fintype.card α) (planes (Y b)))
    (reg : ∀ G : Solutions (Fintype.card α) (planes (Y b)), G ≠ H → Regular G.val (planes (Y b)))
    (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
    (z : SFrame ℂ α β a) (V : TargetSpace α β a)
    (hz : forget z = rearrange (Y b) p q)
    (hg : H.val.map (Reindex.rows ℂ p).toLinearMap = graph z)
    (marks : ∀ i, z.2.1 i ≠ 0) (miss : V ∉ LinearMap.range (differential z))
    (aug : ∀ u, ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w = u + s • V)
    (line : ∀ s : ℂ, rearrange (Y (b+s)) p q = forget z + s • V) :
    SimpleGerm Y b d (point H) := by
  obtain ⟨n,A,hn,eq,pow,sol,sep⟩ :=
    plane_power Y b cap total inj lines (num b).1 H p q z V hz hg marks miss aug line
  obtain ⟨W,good,iw,dis⟩ := others cap total Y b cont (inj b) (lines b) H reg (num b).1 size
  let R := fun t => IsSolution (Y t)
  have small (t : ℂ) : Finite {x // R t x} ∧ Nat.card {x // R t x} ≤ d := by
    have := (num t).1
    exact ⟨Finite.of_equiv _ (equiv (Y t)),
      (Nat.card_congr (equiv (Y t))).symm.trans_le (num t).2⟩
  have cnt : Nat.card {x // R b x} + 1 = d := by
    rw [← Nat.card_congr (equiv (Y b))]
    exact size
  have hd : 2 ≤ d := by
    have : Finite {x // R b x} := (small b).1
    have : Nonempty {x // R b x} := ⟨equiv (Y b) H⟩
    have hpos : 0 < Nat.card {x // R b x} := Nat.card_pos
    omega
  rw [← eq] at dis
  have cw := fun i => (good i).self_of_nhds.1
  have rw' := fun i => (good i).mono fun _ h => h.2
  have two := PenCount.bound hn R b small A sol.self_of_nhds.1 sep
    (sol.mono fun _ h => h.2) W cw rw' iw dis
  subst n
  have all := PenCount.exhaust hd R b small cnt A sol.self_of_nhds.1 sep
    (sol.mono fun _ h => h.2) W cw rw' iw dis
  exact ⟨hd,A,W,eq,pow,good,(sol.and all).mono fun _ h => ⟨h.1.1,h.2⟩⟩

end Schubert.PenSolutions
