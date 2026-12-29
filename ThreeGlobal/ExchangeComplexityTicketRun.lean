module

public import ThreeGlobal.ExchangeComplexityTicketTask
public import ThreeGlobal.ExchangeLRFast

/-!
# A cached rank solver keeping only one ticket and state per shape pair

Use the same center intervals, shortcuts and rank transformations
as the cached solver. Every search now uses lexicographic compression.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {r w : VectorZ ι n}

variable (kernel : Kernel)

section Search

open Score (meet_safe down_safe up_safe)

open DP Joint.Fast

variable [Fintype ι] [DecidableEq ι] {d : ℕ}

@[noinline] def base (e : Fin d ≃ ι) (r : VectorZ ι n) : Fast.Buffer ι n :=
  Fast.memo e ((seek kernel (meetings r) e (meetMin r none,r none - 2)).getD 0)

@[noinline] def low (e : Fin d ≃ ι) (r c : VectorZ ι n) : Fast.Buffer ι n :=
  if euler r c = 0 then ⟨r,r none⟩
  else Fast.memo e ((seek kernel (downward r c) e (0,r none)).getD 0)

@[noinline] def high (e : Fin d ≃ ι) (r w : VectorZ ι n) : Fast.Buffer ι n :=
  if euler w (dims ι n-r) = 0 then ⟨r,r none⟩
  else Fast.memo e ((seek kernel (upward r w) e (r none,min (dims ι n none) (2*r none))).getD 0)

def steps (e : Fin d ≃ ι) (n : ℕ) : Engine.Search ι n :=
  ⟨fun r => (base kernel e r).get,fun r c => (low kernel e r c).get,fun r w => (high kernel e r w).get⟩

variable [Encodable ι] {b c : VectorZ ι n} [CharZero K] [IsAlgClosed L]
    {H P : Fiber ar r} {U R : Packet ι n L}

theorem near (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r) (m : Minimum ar r b)
    (p : Edge b H P) : (base kernel e r).get = rk (H.val ⊓ P.val) := by
  rw [base,Fast.memo_get]
  suffices h : seek kernel (meetings r) e (meetMin r none,r none - 2) = some (rk (H.val ⊓ P.val)) by
    rw [h]; rfl
  refine seek_eq (meet_safe o e) ((o.meet e _).mpr ((Joint.pair_iff q.free _ _ _).mpr ⟨H,P,rfl⟩))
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
    (h : Lower ar H.val c U) : (low kernel e r c).get = rk U := by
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
  rw [Fast.memo_get]
  suffices g : seek kernel (downward r c) e (0,r none) = some (rk U) by rw [g]; rfl
  exact seek_eq (down_safe o e q (H := H) h) ok (Choices.mem_lower q H h) ⟨rk_nonneg U _,
    ((rk_mono h.le).trans_eq H.property.2) _⟩ (fun z hz _ => le z hz _)
    (fun z hz _ => le z hz)

theorem up (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r)
    (h : Upper ar H.val w R) (small : rk R none ≤ 2*r none) : (high kernel e r w).get = rk R := by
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
  rw [Fast.memo_get]
  suffices g : seek kernel (upward r w) e (r none,min (dims ι n none) (2*r none)) = some (rk R) by
    rw [g]; rfl
  exact seek_eq (up_safe o e q (H := H) h) ok (Choices.mem_upper q H h)
    ⟨(H.property.2.symm.le.trans (rk_mono h.le)) _,le_min (bnd _) small⟩
    (fun z hz _ => neg_le_neg (le z hz _)) (fun z hz _ v => neg_le_neg (le z hz v))

theorem outputs (e : Fin d ≃ ι) : Repeat.Correct (steps kernel e n) := by
  constructor
  intro K L _ _ _ _ _ ar r b q p h m X Y g U R w
  have o : Ordinary r := ⟨Pure.complex_copy q X,p,h⟩
  have v := rk_mono (upper_inside q.free (X.balanced q.zero) (Y.balanced q.zero) w) none
  rw [rk_sup,X.property.2,Y.property.2,Pi.sub_apply,Pi.add_apply] at v
  have i := rk_nonneg (X.val ⊓ Y.val) none
  have sm : rk R none ≤ 2 * r none :=
    v.trans (by rw [two_mul]; exact sub_le_self _ i)
  exact ⟨near kernel o e q m g,down kernel o e q (H := X) w.low,up kernel o e q (H := X) w.high sm⟩

end Search

section Run

variable [Fintype ι] [DecidableEq ι] {t : ℕ}

section Count

open Saturate
attribute [local instance] Fast.admissibleDec Fast.shapeDec

def countShape (e : Fin t ≃ ι) (r : VectorZ ι n) (p : ι → Fin k → ℕ) : ℕ :=
  if s : Shape p n (n-k) then
    if Admissible r (ranks (heights s) k) then
      kernel.degree (Product.ofShape s e)
    else 0
  else 0

def count (e : Fin t ≃ ι) (r : VectorZ ι n) : ℕ :=
  let p := Fast.table e (ordinary r)
  countShape kernel e r p.atLabel

omit [DecidableEq ι] in
theorem count_eq (e : Fin t ≃ ι) (r : VectorZ ι n) :
    count kernel e r = Fast.count e r := by
  simp only [count,countShape,Fast.count,Fast.countShape,kernel.degree_eq]

def jump (e : Fin t ≃ ι) (r β : VectorZ ι n) (D : ℕ) : VectorZ ι n × ℕ × ℕ :=
  if β none = 0 then (r,D / count kernel e r,1)
  else nextRank r β D 0 (count kernel e (Fast.memo e (r-β)).get) (count kernel e (Fast.memo e (r+β)).get)

omit [DecidableEq ι] in
theorem jump_eq (e : Fin t ≃ ι) (r β : VectorZ ι n) (D : ℕ) :
    jump kernel e r β D = Fast.jump e r β D := by
  simp only [jump,count_eq,Fast.jump]

end Count

def reduce (e : Fin t ≃ ι) (r : VectorZ ι n) (D : ℕ) : VectorZ ι n × ℕ × ℕ :=
  let h := Fast.memo e r
  let a := base kernel e h.get
  let c := Fast.memo e (dims ι n - (h.get+h.get-a.get))
  let α := low kernel e h.get c.get
  let w := Fast.memo e (a.get+α.get)
  let R := high kernel e h.get w.get
  let y := R.get - h.get
  let l := Fast.memo e (α.get+y)
  let b := Fast.memo e (α.get-a.get-y)
  jump kernel e l.get b.get D

theorem reduce_eq (e : Fin t ≃ ι) (r : VectorZ ι n) (D : ℕ) :
    reduce kernel e r D = Engine.reduce (steps kernel e n) e r D := by
  simp only [reduce,Fast.memo_get,jump_eq,Fast.jump,Fast.count_eq,Engine.reduce,steps,Engine.jump]
  rfl

def run (e : Fin t ≃ ι) :
    ℕ → VectorZ ι n → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel+1, r, D =>
    if D ≤ 1 then [] else
    if fuel = 0 then [(D,1)] else
      let a := reduce kernel e (Saturate.close (Fast.memo e r).get) D
      let N := a.2.1
      let j := a.2.2
      restore N j (run e fuel a.1 (D*j / (N-j+1)))

theorem run_eq (e : Fin t ≃ ι) (fuel : ℕ) (r : VectorZ ι n) (d : ℕ) :
    run kernel e fuel r d = Repeat.run (steps kernel e n) e fuel r d := by
  induction fuel generalizing r d with
  | zero => rfl
  | succ u ih =>
    rw [run,Repeat.run]
    simp only [Fast.memo_get,reduce_eq,ih]

end Run

open ThreePlane.Duality Wreath
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {a : ι → Fin k → ℕ} {d : ℕ}

def outcome (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ) : Answer :=
  if D ≤ 65536 ∧ Certificate.early k m (Fintype.card ι) D = true then Pieri.single D
  else answer (if D = 0 then none else
    some (run kernel e (depth k m (Fintype.card ι)) (ranks (heights s) k) D))

theorem outcome_eq (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ)
    (h : D = genericDegree ℚ n m a) : outcome kernel s e D = answer (Compute.compute s) := by
  rw [outcome]
  split
  next small => exact (Certificate.early_sound s h.symm small.2).symm
  rw [run_eq]
  exact congrArg answer (Repeat.levels_eq (outputs kernel e) s e D h)

def solve (s : Shape a n m) (e : Fin d ≃ ι) : Answer :=
  outcome kernel s e (kernel.degree (Product.ofShape s e))

theorem solve_eq (s : Shape a n m) (e : Fin d ≃ ι) :
    solve kernel s e = answer (Compute.compute s) :=
  outcome_eq kernel s e _ ((kernel.degree_eq _).trans
    ((Product.Hybrid.degree_eq _).trans (Product.generic_degree ℚ s e).symm))

def fromPartitions (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some err => .invalid err
  | none => solve kernel ((validate_eq_none_iff k m l).mp h).2 (Equiv.refl _)

theorem fromPartitions_eq (k m : ℕ) (l : List (List ℕ)) :
    fromPartitions kernel k m l = Compute.classify k m l := by
  unfold fromPartitions Compute.classify
  split <;> split <;> first | exact solve_eq (ι := Fin l.length) kernel _ _ | grind

end ThreePlane.Compute.LR.Packed
