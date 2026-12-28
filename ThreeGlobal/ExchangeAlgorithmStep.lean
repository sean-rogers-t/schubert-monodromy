module

public import ThreeGlobal.ExchangeStairs
public import ThreeGlobal.ExchangeRecoverTower

/-!
# One executable degree reduction on the inward star

Given the two adjacent degrees and the degree of the current problem,
recover the rectangle and select the smaller subset size (lower on ties).
The proofs below use the actual face problems, including complete components.
They do not yet compute geometric degrees or the transformed rank from partitions.
-/

@[expose] public section

namespace ThreePlane.Exchange.Algorithm

open ThreePlane.Pair ThreePlane.Profile Letters Wreath Way

/-- The number of removable letters, with the two adjacent degrees ordered
according to the orientation. Only valid geometric inputs are decoded here. -/
def side (d a b : ℕ) : ℕ := a * (d+b) / (d*d - a*b)

/-- Use the intersection on a tie. The other degree may be at least `d`. -/
def orient (d a b : ℕ) : Way :=
  if side d a b ≤ side d b a then lower else upper

/-- The alphabet size and the smaller subset size, respectively. -/
def level (d a b : ℕ) : ℕ × ℕ :=
  (side d a b + side d b a, min (side d a b) (side d b a))

/-- This is a computation on lists. Correctness includes checking the head
that gets removed for `j > 1`. -/
def restore (N j : ℕ) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (N,j) :: (if j = 1 then xs else xs.tail)

/-- Each quotient is exact, with positive denominator. We first eliminate
the other size using addition, before any natural subtraction. -/
theorem side_exact {d a b r s : ℕ} (ha : 0 < a) (hr : 0 < r)
    (h : d*r = a*(s+1)) (k : d*s = b*(r+1)) (hd : 0 < d) :
    a*b < d*d ∧ (d*d - a*b) * r = a*(d+b) ∧ side d a b = r := by
  have eq : d*d*r = a*(d+b) + a*b*r := by
    calc
      d*d*r = d*(d*r) := Nat.mul_assoc _ _ _
      _ = a*d + a*(d*s) := by rw [h]; ring
      _ = a*(d+b) + a*b*r := by rw [k]; ring
  have lt : a*b < d*d := by
    apply (Nat.mul_lt_mul_right hr).mp
    rw [eq]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos ha (by omega))
  have div : (d*d - a*b)*r = a*(d+b) := by
    rw [Nat.sub_mul]
    exact Nat.sub_eq_of_eq_add eq
  exact ⟨lt,div,by rw [side,← div,Nat.mul_div_cancel_left r (Nat.sub_pos_of_lt lt)]⟩

theorem read_rectangle {d a b r s : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (h : d*r = a*(s+1)) (k : d*s = b*(r+1)) :
    a*b < d*d ∧ (d*d - a*b) ∣ a*(d+b) ∧ (d*d - a*b) ∣ b*(d+a) ∧
      orient d a b = (if r ≤ s then lower else upper) ∧ level d a b = (r+s,min r s) := by
  obtain ⟨lt,dr,er⟩ := side_exact ha hr h k hd
  obtain ⟨_,ds,es⟩ := side_exact hb hs k h hd
  rw [Nat.mul_comm b a] at ds
  exact ⟨lt,⟨r,dr.symm⟩,⟨s,ds.symm⟩,by rw [orient,er,es],by rw [level,er,es]⟩

/-- The new rank, alphabet size and subset size, from the numerical
transform and the relevant degrees. `d` is the original degree. The
collapse case uses `e`, and the other case uses `a,c` for the two faces. -/
def nextRank {ι : Type} {n : ℕ} (t β : VectorZ ι n) (d e a c : ℕ) :
    VectorZ ι n × ℕ × ℕ :=
  if β none = 0 then (t,d/e,1) else
    ((match orient d a c with
      | lower => t-β
      | upper => t+β),level d a c)

noncomputable section

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
  [CharZero K] [IsAlgClosed L] [IsAlgClosed K] {n : ℕ} {ar : ι → Arrows n L}
  {r b t : VectorZ ι n} {P : Fiber ar r} {f : Fiber ar r → Fiber ar t}

/-- Collapse a complete component. The ratio is integral because all fibers
of the component quotient are in bijection by the ambient action. -/
theorem collapse (q : Problem K ar r) (m : Minimum ar r b) (c : CliqueMap K ar r b t f) :
    let d := Nat.card (Fiber ar r)
    let e := Nat.card (Fiber ar t)
    0 < e ∧ e < d ∧ e ∣ d ∧ 2 ≤ d / e ∧ ∀ xs, Tower (action K ar t) xs →
      Tower (action K ar r) ((d / e,1) :: xs) := by
  classical
  obtain ⟨A,B,ed⟩ := m.attains
  let Λ := {X // f X = f A}
  let u : Λ := ⟨A,rfl⟩
  let v : Λ := ⟨B,((c.cliques A B).mpr (Or.inr ed)).symm⟩
  have : Nontrivial Λ := ⟨u,v,fun h => m.ne ed (congrArg Subtype.val h)⟩
  let := q.finite
  let := c.target.finite
  let := Fintype.ofFinite (Fiber ar t)
  let := Fintype.ofFinite Λ
  let a := fun i => (c.equip A i).some.symm
  have pos : 0 < Nat.card (Fiber ar t) := Nat.card_pos_iff.mpr ⟨⟨f A⟩,c.target.finite⟩
  have mul := Nat.card_congr (coordinates f a)
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Λ)] at mul
  have div : Nat.card (Fiber ar r) / Nat.card (Fiber ar t) = Fintype.card Λ := by
    rw [mul,Nat.mul_div_cancel_left _ pos]
  have many : 2 ≤ Fintype.card Λ := Fintype.one_lt_card
  dsimp only
  rw [div]
  refine ⟨pos,c.smaller q m,⟨_,mul⟩,many,fun xs h => ?_⟩
  obtain ⟨g,X,s,mv⟩ := vertical_exists.signed _ _ q m t f c
  obtain ⟨D,p,inv,_,stage⟩ := s.exact dist₀_invariant c.projects (c.orbital q) mv a
  have full := q.full (Nat.card_pos_iff.mpr ⟨⟨A⟩,q.finite⟩)
  rw [full.chain.discrete stage.transport inv] at stage
  exact .layer h (by decide) many (exact_of_rechart stage).singletons

section Oriented

variable [Fintype (Pool b P)]

omit [IsAlgClosed K] in
private theorem no_two_cuts (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (one : w.size b P = 1) :
    ∀ X : Fiber ar r, ∃! A, w.inc b X A := by
  have unique (Y Z : Fiber ar r) (e : Edge b P Y) (f : Edge b P Z) :
      w.cut e = w.cut f := by
    let V : Part b P := ⟨Y,.single e⟩
    let W : Part b P := ⟨Z,.single f⟩
    have E : Near (base b P) V := e
    have F : Near (base b P) W := f
    have le : (w.view (base b P)).card ≤ 1 := one.le
    have eq := Finset.card_le_one.mp le _ (w.exchange rect q m E).1 _
      (w.exchange rect q m F).1
    apply (w.cut_iff q iso e f).mpr
    have h := congrArg Subtype.val eq
    rw [removed_val,removed_val] at h
    exact h
  intro X
  obtain ⟨g,rfl⟩ := q.orbit P X
  obtain ⟨Y,e⟩ := m.neighbor q P
  refine ⟨_,(w.inc_move g _ _).mpr (w.inc_cut e),?_⟩
  intro A
  obtain ⟨C,rfl⟩ := (action K ar (w.dimension r b) g).surjective A
  intro h
  obtain ⟨Z,f,rfl⟩ := w.through q m iso ((w.inc_move g C P).mp h)
  exact congrArg _ (unique Z Y f e)

omit [IsAlgClosed K] in
private theorem many_cuts (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (large : ∀ w : Way, 2 ≤ w.size b P) :
    Missing b P := by
  by_contra nc
  obtain ⟨w,h⟩ := unique_at_clique q m iso rect nc
  obtain ⟨A,B,i,j,ne⟩ := w.multiple rect q m iso (large w) P
  exact ne ((h P).unique i j)

omit [IsAlgClosed K] in
private theorem orientations (w : Way) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (hi : 2*w.size b P ≤ Fintype.card (Pool b P)) :
    ∀ v : Way, w.size b P ≤ v.size b P := by
  have h := (lower.size_bounds (P := P) rect q m).2
  rw [size_lower] at h
  intro v
  cases w <;> cases v <;> simp only [size_lower,size_upper,height] at hi ⊢ <;> omega

/-- Lift the tower through a chosen side of the rectangle. For subset
sizes greater than one the predecessor's first layer is proved on the
same alphabet, not inferred from equality of the group orders. -/
theorem through_faces (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b)
    (hi : 2*w.size b P ≤ Fintype.card (Pool b P))
    (xs : List (ℕ × ℕ)) (old : Tower (action K ar (w.dimension r b)) xs) :
    let N := Fintype.card (Pool b P)
    let j := w.size b P
    (2 ≤ j → xs.head? = some (N,j-1)) ∧ Tower (action K ar r) (restore N j xs) := by
  classical
  have lo := (w.size_bounds (P := P) rect q m).1
  dsimp only
  by_cases one : w.size b P = 1
  · obtain ⟨f,c⟩ := clique_of_unique q m iso w (no_two_cuts w rect q m iso one)
    obtain ⟨pos,_,_,_,build⟩ := collapse q m c
    have ratio := w.degree (P := P) rect q m iso
    have two : 1 ≤ Fintype.card (Pool b P) := by omega
    dsimp only at ratio
    rw [one,Nat.sub_add_cancel two,Nat.mul_one] at ratio
    have eq : Nat.card (Fiber ar r) / Nat.card (w.Faces ar r b) = Fintype.card (Pool b P) := by
      rw [← ratio,Nat.mul_div_cancel_left _ pos]
    rw [restore,one,ite_eq_left rfl,← eq]
    exact ⟨by omega,build xs old⟩
  have big : 2 ≤ w.size b P := by omega
  have nc := many_cuts rect q m iso (fun v => big.trans (orientations w rect q m hi v))
  let := q.finite
  let : Nonempty (Index ar r b) := ⟨index b P⟩
  let := Fintype.ofFinite (Index ar r b)
  have onto := (q.johnson m iso nc).2.2.1
  obtain ⟨e,v,baseFull,stage,prev,_⟩ := w.layers rect q m iso onto big hi
  obtain ⟨ys,tower⟩ := baseFull.tower
  have pred := Tower.layer tower (j := w.size b P - 1) (by omega) (by omega) prev
  rw [old.unique pred,restore,ite_eq_right one,List.tail_cons]
  exact ⟨fun _ => rfl,.layer tower lo hi stage⟩

end Oriented

/-- Correctness at the level of actual balanced packet problems. -/
def Step (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r t : VectorZ ι n) (N j : ℕ) : Prop :=
  let d := Nat.card (Fiber ar r)
  let e := Nat.card (Fiber ar t)
  Problem K ar t ∧ 0 < e ∧ e < d ∧ 1 ≤ j ∧ 2*j ≤ N ∧
    d * j = e * (N-j+1) ∧ d * N.choose (j-1) = e * N.choose j ∧
    ∀ xs, Tower (action K ar t) xs →
      (2 ≤ j → xs.head? = some (N,j-1)) ∧ Tower (action K ar r) (restore N j xs)

/-- No problem of order at most one enters this step. The new rank has
strictly smaller degree and one recovers the old ordered tower from it. -/
theorem collapse_step (q : Problem K ar r) (m : Minimum ar r b) (c : CliqueMap K ar r b t f) :
    Step K ar r t (Nat.card (Fiber ar r) / Nat.card (Fiber ar t)) 1 := by
  obtain ⟨pos,lt,dvd,two,lift⟩ := collapse q m c
  have k := Nat.mul_div_cancel' dvd
  refine ⟨c.target,pos,lt,by decide,two,?_,?_,fun xs h => ⟨by omega,lift xs h⟩⟩
  · rw [Nat.mul_one,Nat.sub_add_cancel (by omega),k]
  · rw [Nat.sub_self,Nat.choose_zero_right,Nat.mul_one,Nat.choose_one_right,k]

/-- Read both sides even if the degree of one does not decrease. -/
theorem faces_step (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b) :
    let d := Nat.card (Fiber ar r)
    let a := Nat.card (Fiber ar (r-b))
    let c := Nat.card (Fiber ar (r+b))
    a*c < d*d ∧ (d*d - a*c) ∣ a*(d+c) ∧ (d*d - a*c) ∣ c*(d+a) ∧
      Step K ar r ((orient d a c).dimension r b) (level d a c).1 (level d a c).2 := by
  classical
  obtain ⟨P,_,_⟩ := m.attains
  let := q.finite
  let : Finite (Pool b P) := pool_finite
  let := Fintype.ofFinite (Pool b P)
  have rect := (q.orbital b).rectangular q iso
  have hd : 0 < Nat.card (Fiber ar r) := Nat.card_pos_iff.mpr ⟨⟨P⟩,q.finite⟩
  have ha := lower.positive q m iso
  have hc := upper.positive q m iso
  obtain ⟨hr,lr⟩ := lower.size_bounds (P := P) rect q m
  obtain ⟨hs,ls⟩ := upper.size_bounds (P := P) rect q m
  have sum : lower.size b P + upper.size b P = Fintype.card (Pool b P) := by
    rw [size_lower,size_upper,height]
    rw [size_lower] at lr
    omega
  have h := (lower.degree (P := P) rect q m iso).symm
  have k := (upper.degree (P := P) rect q m iso).symm
  rw [show Fintype.card (Pool b P) - lower.size b P = upper.size b P by omega] at h
  rw [show Fintype.card (Pool b P) - upper.size b P = lower.size b P by omega] at k
  obtain ⟨lt,da,dc,dir,out⟩ := read_rectangle hd ha hc hr hs h k
  have step (w : Way) (bound : 2*w.size b P ≤ Fintype.card (Pool b P)) :
      Step K ar r (w.dimension r b) (Fintype.card (Pool b P)) (w.size b P) :=
    ⟨w.problem q iso,w.positive q m iso,w.smaller rect q m iso bound,
      (w.size_bounds rect q m).1,bound,(w.degree (P := P) rect q m iso).symm,
      w.binomial_count (P := P) rect q m iso,through_faces w rect q m iso bound⟩
  refine ⟨lt,da,dc,?_⟩
  change Step K ar r ((orient _ (Nat.card (lower.Faces ar r b))
    (Nat.card (upper.Faces ar r b))).dimension r b)
    (level _ (Nat.card (lower.Faces ar r b)) (Nat.card (upper.Faces ar r b))).1
    (level _ (Nat.card (lower.Faces ar r b)) (Nat.card (upper.Faces ar r b))).2
  rw [dir,out,sum]
  by_cases test : lower.size b P ≤ upper.size b P
  · rw [ite_eq_left test,min_eq_left test]
    exact step lower (by omega)
  rw [ite_eq_right test,min_eq_right (le_of_not_ge test)]
  exact step upper (by omega)

/-- Interpret the numerical result using the ranks of the actual packet problems. -/
def advance (ar : ι → Arrows n L) (r t β : VectorZ ι n) : VectorZ ι n × ℕ × ℕ :=
  nextRank t β (Nat.card (Fiber ar r)) (Nat.card (Fiber ar t))
    (Nat.card (Fiber ar (t-β))) (Nat.card (Fiber ar (t+β)))

theorem advance_step (u : Reduction K ar r b t f) (m : Minimum ar r b)
    {X Y : Fiber ar r} (e : Edge b X Y) :
    let β := shift (f X).val (f Y).val
    let s := advance ar r t β
    Step K ar r s.1 s.2.1 s.2.2 := by
  let β := shift (f X).val (f Y).val
  change Step K ar r (advance ar r t β).1 (advance ar r t β).2.1 (advance ar r t β).2.2
  rcases (show 0 ≤ β none from shift_nonneg _ _ none).eq_or_lt with z | p
  · have c : CliqueMap K ar r b t f :=
      ⟨u.target,u.equivariant,u.onto,u.contracts m e z.symm⟩
    rw [advance,nextRank,ite_eq_left z.symm]
    exact collapse_step u.source m c
  have i := u.reindex m e p
  have ht := Nat.card_congr (Equiv.ofBijective f i.bijective)
  have h := (faces_step u.target i.nearest i.iso).2.2.2
  let d := Nat.card (Fiber ar t)
  let a := Nat.card (Fiber ar (t-β))
  let c := Nat.card (Fiber ar (t+β))
  have eq : advance ar r t β = ((orient d a c).dimension t β, level d a c) := by
    rw [advance,nextRank,ite_eq_right p.ne',ht]
    cases orient d a c <;> rfl
  rw [eq]
  obtain ⟨target,pos,lt,lo,hi,adj,bin,lift⟩ := h
  refine ⟨target,pos,lt.trans_eq ht.symm,lo,hi,by rw [ht]; exact adj,
    by rw [ht]; exact bin,fun xs old => ?_⟩
  obtain ⟨head,tow⟩ := lift xs old
  exact ⟨head,tow.transfer (u.same i).symm⟩

/-- Compute the rank of the transformed problem and the edge displacement
from the two extremal ranks. `R` is the inverse image of the upper cut,
so `y` subtracts the old rank, not the lower cut. -/
theorem window_step (q : Problem K ar r) (m : Minimum ar r b)
    {X Y : Fiber ar r} (e : Edge b X Y) {U R : Packet ι n L}
    (w : Window ar X.val Y.val U R) :
    let a := r-b
    let α := rk U
    let y := rk R - r
    let s := advance ar r (α+y) (α-a-y)
    Step K ar r s.1 s.2.1 s.2.2 := by
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  obtain ⟨low,high⟩ := (u.at_edge e).cuts.unique w
  have ht := (f X).property.2.symm.trans (cut_rk low high)
  rw [X.property.2] at ht
  have hβ := exchange_distance q.free (X.balanced q.zero) (Y.balanced q.zero)
    (u.at_edge e) (u.at_edge e.symm) (u.uniform X Y) ((f X).property.2.trans (f Y).property.2.symm)
  rw [core,low,high,show shift X.val Y.val = b from e] at hβ
  have eq : b - (rk R - rk U) = rk U - (r-b) - (rk R-r) := by abel
  have h := advance_step u m e
  dsimp only at h ⊢
  rw [hβ,eq,ht] at h
  exact h

end

end ThreePlane.Exchange.Algorithm
