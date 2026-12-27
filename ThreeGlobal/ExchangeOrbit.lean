module

public import ThreeGlobal.ExchangeOrbitChart
import Mathlib.Algebra.CharZero.Infinite

/-!
# Finite transitive fibers for independent arrows

The prescribed ranks may be arbitrary. Given two subrepresentations,
choose their common chart over the constants. When the Euler pairing
is zero, the two parameter tuples are algebraically independent.
An automorphism matching them fixes the recovered arrow entries.
Finiteness follows by moving one fixed chart along this orbit.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosed L]
    [Fintype ι] {n : ℕ} {ar : ι → Arrows n L} {r : VectorZ ι n}
    {H P : Packet ι n L}

/-- Two packets of a given balanced rank on the same independent arrows
are conjugate by an automorphism fixing every arrow entry. -/
theorem packet_transitive (hi : AlgebraicIndependent K (entries ar))
    (he : euler r (dims ι n - r) = 0) (hH : preserved ar H) (hP : preserved ar P)
    (hr : rk H = r) (pr : rk P = r) :
    ∃ σ : L ≃ₐ[K] L, (∀ t, σ (entries ar t) = entries ar t) ∧
      ∀ v, conjugatePlane σ (H v) = P v := by
  obtain ⟨g, X, Y, hX, hY⟩ := PacketChart.common K hr pr
  have hn : 0 ≤ r := (rk_nonneg H).trans_eq hr
  rw [← hX] at hH
  rw [← hY] at hP
  obtain ⟨σ, hσ⟩ := match_parameters (g.generic_parameters hi hn he hH).1
    (g.generic_parameters hi hn he hP).1
  have e : σ ∘ g.parameters X ar = g.parameters Y ar := funext hσ
  refine ⟨σ, ?_, ?_⟩
  · have h := g.recover_map (g.parameters X ar) σ.toAlgHom
    change g.recover (σ ∘ g.parameters X ar) = σ ∘ g.recover (g.parameters X ar) at h
    rw [e, g.recover_parameters hP, g.recover_parameters hH] at h
    exact fun t => congrFun h.symm t
  · intro v
    rw [← hX, ← hY, ← g.packet_parameters X ar, g.packet_map, e, g.packet_parameters]

/-- All geometric solutions for arbitrary balanced ranks form a finite set,
also over an algebraically closed extension of higher transcendence degree. -/
theorem packet_finite (hi : AlgebraicIndependent K (entries ar))
    (he : euler r (dims ι n - r) = 0) :
    Set.Finite {H : Packet ι n L | preserved ar H ∧ rk H = r} := by
  by_cases h : ∃ H : Packet ι n L, preserved ar H ∧ rk H = r
  · obtain ⟨H, hH, hr⟩ := h
    obtain ⟨g, X, _, hX, _⟩ := PacketChart.common K hr hr
    have hn : 0 ≤ r := (rk_nonneg H).trans_eq hr
    have hpres : preserved ar (g.packet X) := hX.symm ▸ hH
    have hf := finite_parameters (g.generic_parameters hi hn he hpres).2
    apply (hf.image (fun z => g.packet (g.graphs z))).subset
    rintro P ⟨hP, pr⟩
    obtain ⟨σ, fixed, move⟩ := packet_transitive hi he hH hP hr pr
    refine ⟨σ ∘ g.parameters X ar, ⟨σ, fixed, rfl⟩, funext fun v => ?_⟩
    change g.packet (g.graphs (σ ∘ g.parameters X ar)) v = P v
    rw [← g.packet_map, g.packet_parameters, hX, move]
  · exact Set.finite_empty.subset (fun H hH => (h ⟨H, hH⟩).elim)

end ThreePlane.Exchange
