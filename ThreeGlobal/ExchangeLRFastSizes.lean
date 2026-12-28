module

public import ThreeGlobal.ExchangeLRFast

/-! Every adjacent rank fits inside the join of two solutions. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}
open DP Saturate
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    [CharZero K] [IsAlgClosed L]

/-- Local dimension bound including all three possible degree calls, even
the ones omitted by a short circuit. -/
def Sizes (e : Fin d ≃ ι) (r : VectorZ ι n) : Prop :=
  let a := meeting e r
  let α := DP.low e r (dims ι n - (r + r - a))
  let y := capped e r (a+α) - r
  let t := α+y
  let β := α-a-y
  (∀ v, 0 ≤ a v ∧ a v ≤ α v ∧ α v ≤ r v ∧ 0 ≤ y v ∧ y v ≤ r v - a v) ∧
  (∀ z ∈ [t,t-β,t+β], ∀ v, a v ≤ z v ∧ z v ≤ r v + r v - a v)

theorem sizes (e : Fin d ≃ ι) (q : Problem K ar r)
    (p : Inside.Increasing r) (h : Inside.Increasing (dims ι n-r))
    [Nontrivial (Fiber ar r)] : Sizes e r := by
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨A,B,g⟩ := m.attains
  obtain ⟨U,R,w⟩ := window_exists q.free A.property.1 B.property.1
  obtain ⟨u,v,t⟩ := (limited_correct e).outputs q p h m g w
  simp only [limited] at u v t
  have ha := A.balanced q.zero
  have hb := B.balanced q.zero
  have up := rk_mono (upper_inside q.free ha hb w)
  have lo := rk_mono (lower_covers q.free ha hb w)
  have h₁ := (rk_mono w.low.le).trans_eq A.property.2
  have h₂ := A.property.2.symm.le.trans (rk_mono w.high.le)
  rw [rk_sup,A.property.2,B.property.2] at up
  dsimp only [Sizes]
  rw [u,show r+r-rk (A.val ⊓ B.val) = rk (A.val ⊔ B.val) by
    rw [rk_sup,A.property.2,B.property.2],v,t]
  constructor
  · intro i
    have v₁ : rk R i ≤ r i + r i - rk (A.val ⊓ B.val) i := up i
    have v₂ : r i ≤ rk R i := h₂ i
    rw [Pi.sub_apply]
    exact ⟨rk_nonneg _ _,lo i,h₁ i,sub_nonneg.mpr v₂,by omega⟩
  intro z hz i
  have v₁ : rk R i ≤ r i + r i - rk (A.val ⊓ B.val) i := up i
  have v₂ : r i ≤ rk R i := h₂ i
  have v₃ : rk U i ≤ r i := h₁ i
  have v₄ : rk (A.val ⊓ B.val) i ≤ rk U i := lo i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> simp only [Pi.add_apply,Pi.sub_apply] <;> omega

omit [Encodable ι] in
theorem next_le (e : Fin d ≃ ι) (r : VectorZ ι n) (D : ℕ) (h : Sizes e r) (v) :
    (reduce e r D).1 v ≤ 2*r v := by
  rw [reduce_eq]
  dsimp only [Engine.reduce,DP.limited]
  rw [Engine.jump_eq,nextRank]
  dsimp only [Sizes] at h
  have nonneg := (h.1 v).1
  have b := h.2
  split
  · have nb := (b _ List.mem_cons_self v).2
    exact nb.trans (by rw [two_mul]; exact sub_le_self _ nonneg)
  split
  · have nb := (b _ (List.mem_cons_of_mem _ List.mem_cons_self) v).2
    exact nb.trans (by rw [two_mul]; exact sub_le_self _ nonneg)
  have nb := (b _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) v).2
  exact nb.trans (by rw [two_mul]; exact sub_le_self _ nonneg)


end ThreePlane.Compute.LR.Fast
