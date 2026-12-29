module

public import ThreeGlobal.ExchangeComplexitySeparation
public import ThreeGlobal.ExchangeComplexityRadiusDegree
public import ThreeGlobal.ExchangeComplexityForecast

/-!
# A width test for symmetric monodromy

Let w be the largest row after deleting one cell from the first row
of each input (before reordering). The Euler inequality bounds how
far a proper intersection can extend into the k-plane. The orbit gap
then limits the entire tower, even though no pairs were enumerated.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} [Fintype ι] [Encodable ι] [DecidableEq ι] [Field K] [CharZero K]
    {k m n : ℕ} {p : ι → Fin k → ℕ} {w : ι → ℕ}

def excess (k m : ℕ) (w : ι → ℕ) := k + (∑ i, w i) - m

theorem spacing (s : Shape p n m) (width : Width p w)
    (many : 1 < (fromShape s).1) :
    Fast.orbitGap (Fintype.card ι) * (offDiagonal (fromShape s).2 - 1) ≤ excess k m w := by
  let C := AlgebraicClosure ℚ
  obtain ⟨L,_,_,_,ar,hi,_⟩ := packet_bridge C s
  let r := ranks (heights s) k
  have q : Problem C ar r := ⟨hi,euler_shape s⟩
  have t := (classify_packet q).2 (show 0 < (fromShape s).1 by omega)
  have d : 1 < Nat.card (Fiber ar r) := many.trans_eq (degree_eq q)
  have : Nontrivial (Fiber ar r) := by
    rcases subsingleton_or_nontrivial (Fiber ar r) with e|e
    · exact (d.not_ge (Nat.card_eq_one_iff_unique.mpr ⟨e,t.full.nonempty⟩).le).elim
    exact e
  obtain ⟨b,h⟩ := q.minimum
  obtain ⟨A,B,ed⟩ := h.attains
  apply (Fast.Radius.nearest_reserve q h t).trans
  have center : rk (A.val ⊓ B.val) none = r none - b none := by rw [ed.ranks.1]; rfl
  rw [← center]
  by_cases pos : 0 < rk (A.val ⊓ B.val) none
  · have o : DP.Ordinary r :=
      ⟨Pure.complex_copy q A,Inside.increasing s,Inside.increasing_complement s⟩
    let e := (Fintype.equivFin ι).symm
    have hit := (o.meet e (rk (A.val ⊓ B.val))).mpr
      ((Joint.pair_iff q.free _ _ _).mpr ⟨A,B,rfl⟩)
    have lt : rk (A.val ⊓ B.val) none < k := by
      have a : r none = k := rfl
      have := h.pos
      omega
    have le := necessary s width hit pos lt
    unfold excess
    omega
  unfold excess
  omega

theorem full_width (s : Shape p n m) (width : Width p w)
    (gap : excess k m w < Fast.orbitGap (Fintype.card ι))
    (many : 1 < genericDegree K n m p) :
    Tower (geometricAction K n m p) [(genericDegree K n m p,1)] ∧
    Tower (incidenceAction K n m p) [(genericDegree K n m p,1)] := by
  have m1 : 1 < (fromShape s).1 := by rwa [packet_degree K s]
  let xs := (fromShape s).2
  obtain ⟨g,i,_⟩ := fromShape_spec K s (Nat.zero_lt_of_lt m1)
  have b : offDiagonal xs ≤ 1 := by
    have v : Fast.orbitGap (Fintype.card ι) * (offDiagonal xs - 1) <
        Fast.orbitGap (Fintype.card ι) := (spacing s width m1).trans_lt gap
    by_contra! ht
    exact v.not_ge (Nat.le_mul_of_pos_right _ (by omega))
  have gs : Tower (geometricAction K n m p) xs := g
  have incs : Tower (incidenceAction K n m p) xs := i
  have d : genericDegree K n m p = towerDegree xs := gs.degree
  have params := gs.parameters
  match xs with
  | [] =>
    have one : genericDegree K n m p = 1 := d
    omega
  | [(x,y)] =>
    have lo : 1 ≤ y := (params (x,y) (by simp)).1
    simp only [offDiagonal,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] at b
    have e : y = 1 := by omega
    subst y
    have hd : genericDegree K n m p = x := by
      simpa only [towerDegree,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        Nat.choose_one_right,mul_one] using d
    rw [hd]
    exact ⟨gs,incs⟩
  | x :: y :: ys =>
    have lo := (params x (by simp)).1
    have hi := (params y (by simp)).1
    simp only [offDiagonal,List.map_cons,List.sum_cons] at b
    omega

theorem compute_width (K : Type) [Field K] [CharZero K] (s : Shape p n m)
    (width : Width p w)
    (gap : excess k m w < Fast.orbitGap (Fintype.card ι)) : answer (compute s) = Pieri.single (genericDegree K n m p) := by
  unfold Pieri.single
  split
  next zero => rw [(compute_eq_none K s).mpr zero]; rfl
  next pos =>
    split
    next one => rw [(compute_eq_nil K s).mpr one]; rfl
    next many =>
      rw [(compute_eq_some K s _).mpr (full_width s width gap (show 1 < genericDegree K n m p by omega))]
      simp [answer]


end ThreePlane.Compute.LR.Separation
