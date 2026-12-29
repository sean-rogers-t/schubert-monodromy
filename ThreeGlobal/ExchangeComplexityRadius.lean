module

public import ThreeGlobal.ExchangeLRFastHeight

/-!
# Bounding the ranks visited by the reduction

With ℓ off-diagonal orbits, the nearest intersection has dimension at
least g(ℓ−1), where g is the minimum spacing between distinct distances.
All auxiliary ranks are bounded by the sum of the two nearest planes.
Hence each remaining step reserves another g dimensions in this sum.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
open ThreePlane.Duality DP Wreath Saturate

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m d : ℕ}
    {ar : ι → Arrows n L} {r b : VectorZ ι n} {xs : List (ℕ × ℕ)}

/-- Minimum positive separation used in the reduction. -/
def orbitGap (d : ℕ) : ℕ := if d ≤ 3 then 3 else 2

namespace Radius

section
variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem space (q : Problem K ar r) (A B C D : Fiber ar r)
    (lt : shift A.val B.val none < shift C.val D.val none) :
    shift A.val B.val none + (orbitGap (Fintype.card ι) : ℤ) ≤ shift C.val D.val none := by
  have h := star_cost (shift C.val D.val - shift A.val B.val) (q.squares C D A B)
  rw [Pi.sub_apply] at h
  have two : shift A.val B.val none + 2 ≤ shift C.val D.val none := by
    by_contra! bad
    rw [show shift C.val D.val none - shift A.val B.val none = 1 by omega] at h
    norm_num at h
  rw [orbitGap]
  split
  next few =>
    by_contra! bad
    rw [show shift C.val D.val none - shift A.val B.val none = 2 by omega] at h
    norm_num at h
    omega
  · omega

/-- Pack the off-diagonal orbits into intervals of length g up to the
largest proper intersection. Index zero is reserved for the diagonal. -/
theorem nearest_reserve (q : Problem K ar r) (m : Minimum ar r b)
    (t : Tower (ThreePlane.Exchange.action K ar r) xs) :
    orbitGap (Fintype.card ι) * (offDiagonal xs - 1) ≤ (r none - b none).toNat := by
  let g := orbitGap (Fintype.card ι)
  let a := (r none - b none).toNat
  let dist (p : Fiber ar r × Fiber ar r) := shift p.1.val p.2.val none
  let index (p : Fiber ar r × Fiber ar r) :=
    if dist p = 0 then 0 else (r none - dist p).toNat / g + 1
  have fit (p) : index p < a / g + 2 := by
    dsimp only [index]
    split
    · exact Nat.zero_lt_succ _
    next hp =>
      have le : b none ≤ dist p := m.least _ _ (fun eq => hp ((q.separate _ _).mpr eq))
      have cut : (r none - dist p).toNat ≤ a := Int.toNat_le_toNat (by omega)
      have := Nat.div_le_div_right (c := g) cut
      omega
  have same (p u) (h : index p = index u) : dist p = dist u := by
    have bounds (v : Fiber ar r × Fiber ar r) : dist v ≤ r none := by
      simp only [dist,shift,Pi.sub_apply,v.1.property.2]
      exact sub_le_self _ (rk_nonneg _ _)
    have after (x y) (lt : dist x < dist y) :
        dist x + (g : ℤ) ≤ dist y := space q _ _ _ _ lt
    dsimp only [index] at h
    split at h <;> split at h
    · omega
    · exact (Nat.succ_ne_zero _ h.symm).elim
    · exact (Nat.succ_ne_zero _ h).elim
    have hp := bounds p
    have hu := bounds u
    rcases lt_trichotomy (dist p) (dist u) with lt|eq|lt
    · have := after p u lt
      unfold g orbitGap at h this
      split at h <;> split at this <;> omega
    · exact eq
    have := after u p lt
    unfold g orbitGap at h this
    split at h <;> split at this <;> omega
  let f (z : Quotient (allPairs (ThreePlane.Exchange.action K ar r))) : Fin (a/g+2) :=
    ⟨index z.out,fit _⟩
  have inj : Function.Injective f := by
    intro z w h
    have eq := same z.out w.out (congrArg Fin.val h)
    have he : Quotient.mk (allPairs (ThreePlane.Exchange.action K ar r)) z.out = Quotient.mk _ w.out :=
      Quotient.sound (q.pair_center _ _ _ _ eq)
    exact z.out_eq.symm.trans (he.trans w.out_eq)
  have bd := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at bd
  change rankAll (ThreePlane.Exchange.action K ar r) ≤ _ at bd
  rw [t.rank] at bd
  change g * (offDiagonal xs - 1) ≤ a
  unfold g orbitGap at bd ⊢
  split at bd <;> split <;> omega

theorem nearest_gap (q : Problem K ar r) (m : Minimum ar r b) :
    (orbitGap (Fintype.card ι) : ℤ) ≤ b none := by
  obtain ⟨A,B,e⟩ := m.attains
  have eq : shift A.val B.val none = b none := congrFun e _
  have p : shift A.val A.val none = 0 := by rw [shift_self]; rfl
  have := space q A A A B (by have := m.pos; omega)
  omega

end

section
variable [Fintype ι] [Encodable ι] [DecidableEq ι] [CharZero K] [IsAlgClosed L]
    [IsAlgClosed K]

omit [Encodable ι] in
theorem next_join (e : Fin d ≃ ι) (r : VectorZ ι n) (D : ℕ) (h : Sizes e r) (v) :
    (reduce e r D).1 v ≤ r v + r v - meeting e r v := by
  rw [reduce_eq]
  dsimp only [Engine.reduce,DP.limited]
  rw [Engine.jump_eq,nextRank]
  dsimp only [Sizes] at h
  have u := h.2
  split
  · exact (u _ List.mem_cons_self v).2
  split
  · exact (u _ (List.mem_cons_of_mem _ List.mem_cons_self) v).2
  exact (u _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) v).2

/-- A visited rank occurs after some number of actual steps. Both fuel
and the orbit count bound that number. Subtracting the reserve at each
step gives the last inequality. -/
theorem path (e : Fin d ≃ ι) (fuel : ℕ) (q : Problem K ar r)
    (g : Tower (ThreePlane.Exchange.action K ar r) xs) (D : ℕ) (hD : D = Nat.card (Fiber ar r))
    (x : VectorZ ι n) (hx : x ∈ visits e fuel r D) :
    let w := orbitGap (Fintype.card ι)
    ∃ i, i+2 ≤ fuel ∧ i+1 ≤ offDiagonal xs ∧
      w*(i+1) ≤ (r none).toNat ∧
      (x none).toNat + w ≤ 2^i * ((r none).toNat - w*i + w) := by
  induction fuel generalizing r xs D with
  | zero => simp [visits] at hx
  | succ u ih =>
    rw [visits,memo_get] at hx
    split at hx
    · contradiction
    next many =>
      split at hx
      · contradiction
      next ne =>
        have pos : 0 < Nat.card (Fiber ar r) := by omega
        obtain ⟨P⟩ := (Nat.card_pos_iff.mp pos).1
        have c := Nat.card_congr (equiv q P)
        have cc := close_problem q P
        have gg := g.transfer (Pure.saturate_action q P)
        have : Nontrivial (Fiber ar (close r)) := by
          rcases subsingleton_or_nontrivial (Fiber ar (close r)) with s|t
          · exact (many ((hD.trans c).trans (Nat.card_eq_one_iff_unique.mpr
              ⟨s,⟨lift q P⟩⟩)).le).elim
          exact t
        have inc : Inside.Increasing (close r) := by
          intro z
          rw [← rank_hull q P]
          exact increasing q.free (keep ar P.val) z
        have comp : Inside.Increasing (dims ι n-close r) := by
          intro z
          rw [← rank_hull q P]
          exact Saturate.residual ar P.val z
        have o : Ordinary (close r) := ⟨Pure.complex_copy cc (lift q P),inc,comp⟩
        obtain ⟨b,m⟩ := cc.minimum
        obtain ⟨A,B,ed⟩ := m.attains
        have cut : meeting e (close r) none = r none - b none := by
          rw [near o e cc m ed,ed.ranks.1]
          rfl
        let w := orbitGap (Fintype.card ι)
        have reserve : w*(offDiagonal xs-1) ≤ (r none - b none).toNat :=
          nearest_reserve (r := close r) cc m gg
        have width : (w : ℤ) ≤ b none := nearest_gap cc m
        have nonneg : 0 ≤ r none - b none := by
          rw [← cut]
          exact ((sizes e cc inc comp).1 _).1
        obtain ⟨p,more,_,lo,_,adj,_,lift'⟩ := reduce_step cc
        let ys := (Algorithm.classify (Algorithm.reduce (close r)).1).2
        have old : Tower (ThreePlane.Exchange.action K ar (Algorithm.reduce (close r)).1) ys :=
          (classify_packet p).2 (more.trans_eq (classify_packet p).1.symm)
        obtain ⟨hd,t⟩ := lift' _ old
        have step : offDiagonal xs = offDiagonal ys + 1 := by
          rw [gg.unique t,restore_length lo hd]
        dsimp only at hx ⊢
        rw [List.mem_cons] at hx
        rcases hx with rfl | mem
        · refine ⟨0,by omega,by omega,?_,?_⟩
          · rw [Nat.zero_add,Nat.mul_one]
            change w ≤ (r none).toNat
            omega
          simp [close]
        have red : reduce e (close r) D = Algorithm.reduce (close r) := by
          rw [reduce_eq,Repeat.step_correct (limited_correct e) e q P,
              hD,c,← degree_eq cc,Engine.reduce_eq Pure.jacobian_correct e cc]
        have nb := next_join e _ D (sizes e cc inc comp) none
        rw [red,cut,close] at nb
        rw [red,hD,c,adj,Nat.mul_div_cancel _ (Nat.succ_pos _)] at mem
        obtain ⟨i,fi,li,wi,bi⟩ := ih p old _ rfl mem
        have req := (Nat.mul_le_mul_left w (show i+1 ≤ offDiagonal xs-1 by omega)).trans reserve
        refine ⟨i+1,by omega,by omega,?_,bi.trans ?_⟩
        · change w*(i+1+1) ≤ _
          rw [Nat.mul_succ w (i+1)]
          omega
        rw [pow_succ,Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        change ((Algorithm.reduce (close r)).1 none).toNat - w*i + w ≤
          2*((r none).toNat - w*(i+1) + w)
        change w*(i+1) ≤ _ at wi
        rw [Nat.mul_succ] at req wi ⊢
        omega

end

/-- Rank envelope after a given number of reductions. -/
def envelope (k w i : ℕ) := 2^i * (k - w*i + w) - w

theorem envelope_self (k w : ℕ) : envelope k w 0 = k := by
  simp [envelope]

theorem envelope_mono_k {a b : ℕ} (le : a ≤ b) (w i : ℕ) :
    envelope a w i ≤ envelope b w i := by
  unfold envelope
  gcongr

theorem envelope_mono_i {i j k w : ℕ} (le : i ≤ j) (b : w*j ≤ k) :
    envelope k w i ≤ envelope k w j := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [Nat.mul_succ] at b
    apply (ih (by omega)).trans
    unfold envelope
    apply Nat.sub_le_sub_right
    rw [pow_succ,Nat.mul_assoc,Nat.mul_succ]
    apply Nat.mul_le_mul_left
    omega

theorem envelope_gap (k i : ℕ) (b : 3*i ≤ k) :
    envelope k 3 i ≤ envelope k 2 i := by
  by_cases z : i = 0
  · simp [z,envelope_self]
  unfold envelope
  have h : 2^i * (k-3*i+3) ≤ 2^i * (k-2*i+2) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem envelope_old (k w i : ℕ) (hw : w ≤ k ∨ i = 0) : envelope k w i ≤ 2^i * k := by
  cases i with
  | zero => simp [envelope_self]
  | succ i =>
    unfold envelope
    apply (Nat.sub_le _ _).trans
    apply Nat.mul_le_mul_left
    rw [Nat.mul_succ]
    omega

end Radius

open Radius

/-- Uses both dimensions and the number of labels. -/
def localHeight (k m d : ℕ) := envelope k (orbitGap d) (depth k m d - 2)

/-- A bound determined by the initial height only. -/
def orbitHeight (k : ℕ) := envelope k 2 (k/2-2)

theorem orbitHeight_mono : Monotone orbitHeight := by
  intro a b h
  apply (envelope_mono_k h 2 (a/2-2)).trans
  exact envelope_mono_i (by omega) (by omega)

theorem le_orbitHeight (k : ℕ) : k ≤ orbitHeight k := by
  calc k = envelope k 2 0 := (envelope_self ..).symm
       _ ≤ _ := envelope_mono_i (Nat.zero_le _) (by omega)

theorem orbitHeight_le (k : ℕ) : orbitHeight k ≤ 2^(k/2-2)*k :=
  envelope_old _ _ _ (by omega)

theorem localHeight_le (k m d : ℕ) : localHeight k m d ≤ orbitHeight k := by
  unfold localHeight orbitHeight orbitGap depth
  split
  · exact (envelope_gap _ _ (by omega)).trans (envelope_mono_i (by omega) (by omega))
  exact envelope_mono_i (by omega) (by omega)

variable [Fintype ι] [Encodable ι] [DecidableEq ι] {p : ι → Fin k → ℕ}

theorem trace_localHeight (s : Shape p n m) (e : Fin d ≃ ι) {x : VectorZ ι n}
    (h : x ∈ trace s e) : (x none).toNat ≤ localHeight k m d := by
  let C := AlgebraicClosure ℚ
  obtain ⟨L,_,_,_,ar,hi,_⟩ := packet_bridge C s
  let r := ranks (heights s) k
  have q : Problem C ar r := ⟨hi,euler_shape s⟩
  have de : Product.degree (Product.ofShape s e) = Nat.card (Fiber ar r) :=
    (Product.generic_degree ℚ s e).symm.trans ((packet_degree ℚ s).symm.trans (degree_eq q))
  have pos : 0 < Nat.card (Fiber ar r) := by
    by_contra! z
    unfold trace at h
    cases eq : depth k m (Fintype.card ι) with
    | zero => simp [eq,visits] at h
    | succ u => simp [eq,visits,show Product.degree (Product.ofShape s e) ≤ 1 by omega] at h
  have tower := (classify_packet q).2 (pos.trans_eq (classify_packet q).1.symm)
  obtain ⟨i,fi,_,_,bi⟩ := path e (depth k m (Fintype.card ι)) q tower _ de x h
  rw [show Fintype.card ι = d by rw [← Fintype.card_congr e,Fintype.card_fin]] at fi bi
  rw [show (r none).toNat = k by exact Int.toNat_natCast k] at bi
  have b : orbitGap d * (depth k m d - 2) ≤ k := by
    unfold orbitGap depth
    split <;> omega
  have hb : (x none).toNat ≤ envelope k (orbitGap d) i := by
    unfold envelope
    omega
  exact hb.trans (envelope_mono_i (by omega) b)

theorem trace_orbitHeight (s : Shape p n m) (e : Fin d ≃ ι) {x : VectorZ ι n}
    (h : x ∈ trace s e) : (x none).toNat ≤ orbitHeight k :=
  (trace_localHeight s e h).trans (localHeight_le ..)

end ThreePlane.Compute.LR.Fast
