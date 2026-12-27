module

public import ThreeGlobal.BranchArrowSignRank

/-!
# Common integral coordinates at the two reduced packets
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace PacketChart
open Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt
variable {r : VectorZ ι n} (g : PacketChart K r)

def Pivoted (U W : g.Graphs E) : Prop :=
  ∀ v, IsUnit (W v - U v).toBlocks₁₁ ∧ (W v - U v).rank ≤ Fintype.card (g.gauge v).vertex.P

end PacketChart

namespace Branch

open ThreePlane.Frame
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ} {r : VectorZ ι n}
    {ar : ι → Arrows n L} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

namespace Duo

theorem common_chart [CharZero K] [IsLocalHom ρ]
    (d : Duo f j ρ X) (e : Duo f j ρ Y) :
    ∃ (g : PacketChart K r) (U V W : g.Graphs R),
      g.evalAt U j = X.val ∧ g.evalAt V j = (action K ar r f X).val ∧ g.evalAt W j = Y.val ∧
      g.evalAt U ρ = d.special ∧ g.evalAt W ρ = e.special ∧
      (∀ v, (V v).map ρ = (U v).map ρ) ∧
      g.Pivoted (fun v => (U v).map ρ) (fun v => (W v).map ρ) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  choose G hG using fun v => exists_gauge K (d.special v) (e.special v)
    (show Good (r v).toNat _ by
      change Good _ ((d.g.gauge v).plane ((d.U v).map ρ))
      exact (d.g.gauge v).good _)
    (show Good (r v).toNat _ by
      change Good _ ((e.g.gauge v).plane ((e.U v).map ρ))
      exact (e.g.gauge v).good _)
  let p := fun v => Classical.choice (hG v)
  choose U hU rU using fun v => (G v).exists_lift_plane ρ _
    ((d.g.gauge v).good (d.U v)) (p v).patch.X
    (by rw [← Gauge.plane_map]; exact (p v).left.symm)
  choose V hV rV using fun v => (G v).exists_lift_plane ρ _
    ((d.g.gauge v).good (d.V v)) (p v).patch.X
    (by rw [← Gauge.plane_map,d.same]; exact (p v).left.symm)
  choose W hW rW using fun v => (G v).exists_lift_plane ρ _
    ((e.g.gauge v).good (e.U v)) ((p v).patch.X + (p v).patch.Y)
    (by rw [← Gauge.plane_map]; exact (p v).right.symm)
  refine ⟨⟨G⟩,U,V,W,Eq.trans ?_ d.first,Eq.trans ?_ d.second,Eq.trans ?_ e.first,
    ?_,?_,fun v => (rV v).trans (rU v).symm,?_⟩
  · funext v
    change (G v).plane _ = (d.g.gauge v).plane _
    rw [Gauge.plane_map,Gauge.plane_map,hU]
  · funext v
    change (G v).plane _ = (d.g.gauge v).plane _
    rw [Gauge.plane_map,Gauge.plane_map,hV]
  · funext v
    change (G v).plane _ = (e.g.gauge v).plane _
    rw [Gauge.plane_map,Gauge.plane_map,hW]
  · funext v
    change (G v).plane _ = _
    simp only [rU]
    exact (p v).left
  · funext v
    change (G v).plane _ = _
    simp only [rW]
    exact (p v).right
  intro v
  simp only [rU,rW,add_sub_cancel_left]
  exact ⟨(p v).patch.pivot,(p v).rank⟩

theorem scale [Fintype ι] (q : Problem K ar r) (x y : Fiber ar r)
    (g : PacketChart K r) (U V : g.Graphs R) (ne : y ≠ x)
    (hj : Function.Injective j) (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (hU : g.evalAt U j = x.val) (hV : g.evalAt V j = y.val)
    (hs : ∀ v, (V v).map ρ = (U v).map ρ) :
    ∃ t : R, t ≠ 0 ∧ ρ t = 0 ∧
      (∀ v i k, t ∣ V v i k - U v i k) ∧ ∃ v i k, V v i k - U v i k = t := by
  classical
  let F := coordField K (entries ar)
  let B : g.GraphSlot → R := fun a => g.graphValues V a - g.graphValues U a
  have alg (z : Fiber ar r) (T : g.Graphs R) (e : g.evalAt T j = z.val) (a : g.GraphSlot) :
      IsAlgebraic F (j (g.graphValues T a)) := by
    have vp : preserved ar (g.evalAt T j) := e.symm ▸ z.property.1
    have nn := (rk_nonneg z.val).trans_eq z.property.2
    exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (Set.range (entries ar))) F L).mp
      ((g.generic_parameters q.free nn q.zero vp).2 (.inl a))
  have ha (a) : IsAlgebraic F (j (B a)) := by
    rw [show B a = _ from rfl,map_sub]
    exact (alg y V hV a).sub (alg x U hU a)
  have nz : ∃ a, B a ≠ 0 := by
    by_contra! h
    have e : V = U := funext fun v => Matrix.ext fun i k =>
      sub_eq_zero.mp (h ⟨v,i,k⟩)
    exact ne (Subtype.ext (hV.symm.trans ((congrArg (fun T => g.evalAt T j) e).trans hU)))
  let : LE g.GraphSlot := ⟨fun a b => B b ∣ B a⟩
  have : IsTrans g.GraphSlot (· ≤ ·) := ⟨fun _ _ _ ab bc => dvd_trans bc ab⟩
  obtain ⟨a,an,hm⟩ := (Set.toFinite {a | B a ≠ 0}).exists_maximal nz
  have red : ρ (B a) = 0 := by
    rw [show B a = _ from rfl,map_sub]
    exact sub_eq_zero.mpr (congrFun (congrFun (hs a.1) a.2.1) a.2.2)
  refine ⟨B a,an,red,?_,a.1,a.2.1,a.2.2,rfl⟩
  intro v i k
  let b : g.GraphSlot := ⟨v,i,k⟩
  change B a ∣ B b
  by_cases h : B b = 0
  · rw [h]
    exact dvd_zero _
  have nx := (map_ne_zero_iff j hj).mpr h
  have ny := (map_ne_zero_iff j hj).mpr (show B a ≠ 0 from an)
  have hq : IsAlgebraic F (j (B b) / j (B a)) := mem_algebraicClosure_iff.mp
    ((algebraicClosure F L).div_mem (mem_algebraicClosure_iff.mpr (ha b))
      (mem_algebraicClosure_iff.mpr (ha a)))
  rcases hc _ hq with ⟨z,hz⟩|⟨z,hz⟩
  · change j z = _ at hz
    exact ⟨z,hj (by rw [map_mul,mul_comm,← (eq_div_iff ny).mp hz])⟩
  change j z = _ at hz
  rw [inv_div] at hz
  exact hm h ⟨z,hj (by rw [map_mul,mul_comm,← (eq_div_iff nx).mp hz])⟩

end Duo

end Branch

end ThreePlane.Exchange
