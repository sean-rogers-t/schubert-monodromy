module

public import ThreeGlobal.ExchangeLRDPSound

/-! Merging two prefixes with the same shapes and Euler value preserves a maximizing witness. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
variable {s t : ℕ} {menu : Menu ι n k m s t} {l : List ι} {S : State ι n k m s t}
  [DecidableEq ι] {f : Trans k m} {g : Trans s t}

theorem nil_eq {x : Part k m} (h : 0 < product [] x) : x = emptyPart k m := by
  apply (empty_iff x).mpr
  by_contra ne
  rw [product_nil,ite_eq_right ne] at h
  exact absurd h (Nat.lt_irrefl _)

theorem complete (hf : Exact f) (hg : Exact g) (h : Reach menu l S) :
    ∃ R ∈ compute f g menu l, R.code = S.code ∧ S.value ≤ R.value := by
  induction l generalizing S with
  | nil =>
    refine ⟨_,List.mem_singleton_self _,code_iff.mpr ?_,?_⟩
    · exact ⟨h.score.symm,(nil_eq h.left).symm,(nil_eq h.right).symm⟩
    rw [h.value]
    exact le_refl _
  | cons i l ih =>
    obtain ⟨x,hx,ex⟩ := (hf _ _ _).mp h.left
    obtain ⟨y,hy,ey⟩ := (hg _ _ _).mp h.right
    let a := S.use i
    let t : State ι n k m s t := ⟨S.use,x,y,S.score-a.score,S.value-a.value⟩
    have ht : Reach menu l t := by
      refine ⟨fun j hj => h.valid j (List.mem_cons_of_mem _ hj),hx,hy,?_,?_⟩
      · simp only [t,h.score,List.map_cons,List.sum_cons,a,add_sub_cancel_left]
      simp only [t,h.value,List.map_cons,List.sum_cons,a,add_sub_cancel_left]
    obtain ⟨R,hR,e,le⟩ := ih ht
    obtain ⟨hs,hl,hr⟩ := code_iff.mp e
    let Q := insert R i a S.left S.right
    have mq : Q ∈ (menu i).flatMap fun b =>
        (compute f g menu l).flatMap (advance f g i b) := by
      refine List.mem_flatMap.mpr ⟨a,h.valid _ List.mem_cons_self,
        List.mem_flatMap.mpr ⟨R,hR,List.mem_flatMap.mpr ⟨S.left,?_,
        List.mem_map.mpr ⟨S.right,?_,rfl⟩⟩⟩⟩
      · rw [hl]
        exact ex
      rw [hr]
      exact ey
    obtain ⟨V,hV,eq,mv⟩ := improve State.code State.value mq
    refine ⟨V,hV,eq.trans (code_iff.mpr ⟨?_,rfl,rfl⟩),le_trans ?_ mv⟩
    · change a.score + R.score = S.score
      rw [hs]
      exact add_sub_cancel _ _
    change S.value ≤ a.value + R.value
    exact sub_le_iff_le_add'.mp le

end ThreePlane.Compute.LR.DP
