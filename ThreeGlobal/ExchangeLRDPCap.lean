module

public import ThreeGlobal.ExchangeLRDP

/-! The upper search only needs quotient heights up to the current rank. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    [CharZero K] [IsAlgClosed L] {H : Fiber ar r} {R : Packet ι n L}

def capped (e : Fin d ≃ ι) (r w : VectorZ ι n) :=
  if euler w (dims ι n - r) = 0 then r else
    (upward r w).find e (r none,min (dims ι n none) (2*r none))

theorem up_capped (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r)
    (h : Upper ar H.val w R) (small : rk R none ≤ 2*r none) : capped e r w = rk R := by
  rw [capped]
  split
  next zero =>
    have eq := h.least _ H.property.1 le_rfl (by rwa [H.property.2])
    rw [le_antisymm eq h.le,H.property.2]
  have ok := (o.up e w (rk R)).mpr ⟨h.zero,(Profiles.above q H _).mpr ⟨⟨R,h.keep,rfl⟩,h.le⟩⟩
  have le (z) (hz : (upward r w).Feasible e z) : rk R ≤ z := by
    obtain ⟨zero,v⟩ := (o.up e w z).mp hz
    obtain ⟨A,a⟩ := (Profiles.above q H _).mp v
    exact (rk_mono (h.least A.val A.property.1 a (by rwa [A.property.2]))).trans_eq A.property.2
  have bnd : rk R ≤ dims ι n := (rk_mono (show R ≤ ⊤ from le_top)).trans_eq rk_top
  exact Task.find_eq ok (Choices.mem_upper q H h)
    ⟨(H.property.2.symm.le.trans (rk_mono h.le)) _,le_min (bnd _) small⟩
    (fun z hz _ => neg_le_neg (le z hz _)) (fun z hz _ v => neg_le_neg (le z hz v))

def limited (e : Fin d ≃ ι) (n : ℕ) : Engine.Search ι n :=
  ⟨meeting e,low e,capped e⟩

theorem limited_correct (e : Fin d ≃ ι) : Repeat.Correct (limited e n) := by
  constructor
  intro K L _ _ _ _ _ ar r b q p h m X Y g U R w
  have o : Ordinary r := ⟨Pure.complex_copy q X,p,h⟩
  have v := rk_mono (upper_inside q.free (X.balanced q.zero) (Y.balanced q.zero) w) none
  rw [rk_sup,X.property.2,Y.property.2,Pi.sub_apply,Pi.add_apply] at v
  have i := rk_nonneg (X.val ⊓ Y.val) none
  have sm : rk R none ≤ 2 * r none :=
    v.trans (by rw [two_mul]; exact sub_le_self _ i)
  exact ⟨near o e q m g,down o e q (H := X) w.low,up_capped o e q (H := X) w.high sm⟩


end ThreePlane.Compute.LR.DP
