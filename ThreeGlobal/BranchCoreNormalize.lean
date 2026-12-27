module

public import ThreeGlobal.BranchCoreProjective
public import ThreeGlobal.BranchCoreLine

/-!
# A common denominator for every moved sheet
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame
namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}



open ThreePlane.Cover
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

namespace Duo


section Division

variable {F α : Type} [Field F] [Algebra F L]

private theorem divide [Finite α] (j : R →ₐ[K] L) (hj : Function.Injective j)
    (hc : Compares F j.toRingHom) (A : α → R)
    (ha : ∀ a, IsAlgebraic F (j (A a))) (ne : ∃ a, A a ≠ 0) :
    ∃ u : R, u ≠ 0 ∧ ∃ B : α → R, (∀ a, A a = u * B a) ∧ ∃ a, B a = 1 := by
  classical
  let : LE α := ⟨fun a b => A b ∣ A a⟩
  have : IsTrans α (· ≤ ·) := ⟨fun _ _ _ ab bc => dvd_trans bc ab⟩
  obtain ⟨k, hk, hm⟩ := (Set.toFinite {a | A a ≠ 0}).exists_maximal ne
  have all (a) : A k ∣ A a := by
    by_cases h : A a = 0
    · rw [h]
      exact dvd_zero _
    have nx := (map_ne_zero_iff j hj).mpr h
    have ny := (map_ne_zero_iff j hj).mpr hk
    have hq : IsAlgebraic F (j (A a) / j (A k)) := mem_algebraicClosure_iff.mp
      ((algebraicClosure F L).div_mem (mem_algebraicClosure_iff.mpr (ha a))
        (mem_algebraicClosure_iff.mpr (ha k)))
    rcases hc _ hq with ⟨z,hz⟩|⟨z,hz⟩
    · change j z = _ at hz
      exact ⟨z,hj (by rw [map_mul,mul_comm,← (eq_div_iff ny).mp hz])⟩
    change j z = _ at hz
    rw [inv_div] at hz
    exact hm h ⟨z,hj (by rw [map_mul,mul_comm,← (eq_div_iff nx).mp hz])⟩
  choose B hB using all
  refine ⟨A k,hk,B,hB,k,?_⟩
  apply hj
  apply mul_left_cancel₀ ((map_ne_zero_iff j hj).mpr hk)
  rw [← map_mul,← hB,map_one,mul_one]

end Division

variable [Fintype ι]

private theorem proj_alg (q : Problem K ar r) {g : PacketChart K r}
    (T : g.Graphs R) (e : g.evalAt T j = X.val) (v i k) :
    IsAlgebraic (coordField K (entries ar)) (j (g.splitProj T v i k)) := by
  let F := coordField K (entries ar)
  let A := algebraicClosure F L
  have vp : preserved ar (g.evalAt T j) := e.symm ▸ X.property.1
  have nn := (rk_nonneg X.val).trans_eq X.property.2
  have a := (g.generic_parameters q.free nn q.zero vp).2
  have alg (v u w) : IsAlgebraic F (j (T v u w)) :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (Set.range (entries ar))) F L).mp
      (a (.inl ⟨v,u,w⟩))
  let U : g.Graphs A := fun w => Matrix.of fun b c =>
    ⟨j (T w b c),mem_algebraicClosure_iff.mpr (alg w b c)⟩
  let l := A.val.restrictScalars K
  have eq : (g.splitProj T v).map j = (g.splitProj U v).map l := by
    rw [PacketChart.proj_map,PacketChart.proj_map]
    rfl
  have he : j (g.splitProj T v i k) = (g.splitProj U v i k : L) := congrFun (congrFun eq i) k
  rw [he]
  exact mem_algebraicClosure_iff.mp (g.splitProj U v i k).property

private theorem diff_alg (d : Duo f j ρ X) (q : Problem K ar r) (v i k) :
    IsAlgebraic (coordField K (entries ar)) (j (d.diff v i k)) := by
  rw [diff,Matrix.sub_apply,map_sub]
  exact (proj_alg q d.V d.second v i k).sub (proj_alg q d.U d.first v i k)

omit [Fintype ι] in
theorem diff_ne (d : Duo f j ρ X) (m : action K ar r f X ≠ X) :
    ∃ v i k, d.diff v i k ≠ 0 := by
  by_contra! hn
  apply m
  apply Subtype.ext
  rw [← d.first,← d.second]
  funext v
  have e : d.g.splitProj d.V v = d.g.splitProj d.U v :=
    sub_eq_zero.mp (Matrix.ext fun i k => hn v i k)
  have h := congrArg (fun A => A.map j) e
  rw [PacketChart.proj_map,PacketChart.proj_map] at h
  apply le_antisymm
  · apply (PacketChart.proj_le _ _ _).mpr
    rw [h,PacketChart.proj_absorb]
  apply (PacketChart.proj_le _ _ _).mpr
  rw [h,PacketChart.proj_absorb]

variable [CharZero K] [IsAlgClosed L]

theorem normalize (q : Problem K ar r) (hj : Function.Injective j)
    (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (d : ∀ X : Fiber ar r, Duo f j ρ X) (m : action K ar r f X ≠ X) :
    ∃ u : R, u ≠ 0 ∧ ∃ Z : ∀ Y, (d Y).Normalized u,
      ∃ P, action K ar r f P ≠ P ∧ (Z P).vel ≠ 0 := by
  classical
  let := q.finite
  let α := Fiber ar r × (Σ v : ArmVertex ι n, Fin (armDim v) × Fin (armDim v))
  let A (a : α) : R := (d a.1).diff a.2.1 a.2.2.1 a.2.2.2
  obtain ⟨v,i,k,h⟩ := (d X).diff_ne m
  obtain ⟨u,hu,B,hB,⟨P,v,i,k⟩,one⟩ := divide j hj hc A
    (fun z => (d z.1).diff_alg q _ _ _) ⟨⟨X,v,i,k⟩,h⟩
  let Z (Y) : (d Y).Normalized u :=
    ⟨fun w => Matrix.of fun a b => B ⟨Y,w,a,b⟩,fun w =>
      Matrix.ext fun a b => hB ⟨Y,w,a,b⟩⟩
  refine ⟨u,hu,Z,P,?_,?_⟩
  · intro eq
    have same : (d P).g.evalAt (d P).U j = (d P).g.evalAt (d P).V j := by
      rw [(d P).first,(d P).second,eq]
    have e := (PacketChart.proj_le _ _ v).mp (same.le v)
    rw [PacketChart.proj_absorb] at e
    have dn : ((d P).diff v).map j = 0 := by
      rw [diff,Matrix.map_sub _ (map_sub j),PacketChart.proj_map,PacketChart.proj_map,e,sub_self]
    have hz : j (A ⟨P,v,i,k⟩) = 0 := congrFun (congrFun dn i) k
    rw [hB,one,mul_one] at hz
    exact hu ((map_eq_zero_iff j hj).mp hz)
  intro hz
  have e : ρ (B ⟨P,v,i,k⟩) = 0 := congrFun (congrFun (congrFun hz v) i) k
  rw [one,map_one] at e
  exact one_ne_zero e

end Duo

end Branch

end ThreePlane.Exchange
