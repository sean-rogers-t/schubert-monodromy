module

public import ThreeGlobal.ExchangeLRDPRequests
public import ThreeGlobal.ExchangeLRRepeat

/-! The optimizing outputs are exactly the nearest-pair, lower and upper ranks. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Joint.Fast
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    {b c : VectorZ ι n} [CharZero K] [IsAlgClosed L]
    {H P : Fiber ar r} {U R : Packet ι n L}

def meeting (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  (meetings r).find e (meetMin r none,r none - 2)

def low (e : Fin d ≃ ι) (r c : VectorZ ι n) :=
  if euler r c = 0 then r else (downward r c).find e (0,r none)

def high (e : Fin d ≃ ι) (r w : VectorZ ι n) :=
  if euler w (dims ι n - r) = 0 then r else (upward r w).find e (r none,dims ι n none)

theorem near (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r) (m : Minimum ar r b)
    (p : Edge b H P) : meeting e r = rk (H.val ⊓ P.val) := by
  refine Task.find_eq ((o.meet e _).mpr ((Joint.pair_iff q.free _ _ _).mpr ⟨H,P,rfl⟩))
    (Choices.mem_meet q H P) ⟨meet_floor H P _,meet_ceiling_center q H P (m.ne p)⟩ ?_ ?_
  · intro z hz h
    obtain ⟨X,Y,rfl⟩ := (Joint.pair_iff q.free _ _ _).mp ((o.meet e z).mp hz)
    have ne : X ≠ Y := by
      rintro rfl
      have a := h.2
      rw [inf_idem,X.property.2] at a
      omega
    have le := m.least X Y ne
    rw [← show shift H.val P.val = b from p] at le
    simp only [shift,H.property.2,X.property.2,Pi.sub_apply] at le
    change rk (X.val ⊓ Y.val) none ≤ rk (H.val ⊓ P.val) none
    omega

  intro z hz eq v
  obtain ⟨X,Y,rfl⟩ := (Joint.pair_iff q.free _ _ _).mp ((o.meet e z).mp hz)
  have ed : Edge b X Y := m.center q (by
    rw [← show shift H.val P.val = b from p,shift,shift,X.property.2,H.property.2,
      Pi.sub_apply,Pi.sub_apply,eq])
  rw [ed.ranks.1,p.ranks.1]

theorem down (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r)
    (h : Lower ar H.val c U) : low e r c = rk U := by
  rw [low]
  split
  next zero =>
    have eq := h.greatest _ H.property.1 le_rfl (by rwa [H.property.2])
    rw [le_antisymm h.le eq,H.property.2]
  have ok := (o.down e c (rk U)).mpr ⟨h.zero,(Profiles.below q H _).mpr ⟨⟨U,h.keep,rfl⟩,h.le⟩⟩
  have le (z) (hz : (downward r c).Feasible e z) : z ≤ rk U := by
    obtain ⟨zero,v⟩ := (o.down e c z).mp hz
    obtain ⟨A,a⟩ := (Profiles.below q H _).mp v
    exact A.property.2.symm.le.trans (rk_mono (h.greatest A.val A.property.1 a
      (by rwa [A.property.2])))
  exact Task.find_eq ok (Choices.mem_lower q H h) ⟨rk_nonneg U _,
    ((rk_mono h.le).trans_eq H.property.2) _⟩ (fun z hz _ => le z hz _)
    (fun z hz _ => le z hz)

theorem up (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r)
    (h : Upper ar H.val w R) : high e r w = rk R := by
  rw [high]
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
    ⟨(H.property.2.symm.le.trans (rk_mono h.le)) _,bnd _⟩
    (fun z hz _ => neg_le_neg (le z hz _)) (fun z hz _ v => neg_le_neg (le z hz v))

end ThreePlane.Compute.LR.DP
