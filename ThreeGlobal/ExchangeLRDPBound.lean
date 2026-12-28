module

public import ThreeGlobal.ExchangeLRDPBoundNodes

/-!
# Local size bounds for the arm dynamic program

* `compute_sublist_le` bounds the compressed state list by a score
  interval times the two rectangular partition counts. The estimate
  works at every processed prefix, even for arbitrary transition lists.
* `unpruned_length` counts the list entering compression exactly by
  products of binary support sizes. `candidates_le` bounds the sum of
  those lengths over the arm traversal using the largest area classes.
* For each of the three searches on ordinary input, summation by parts
  bounds the score width. Flat steps bound the local choice lists.
  The `Ordinary` lemmas ending in `_sum` add over all trial centers.
  The bounds on `armNodes` include failed branches.
* The combined estimates below cover a meeting, a lower cut, and a
  capped upper cut, without removing centers skipped by early return.
  The full uncapped upper interval is treated in `Ordinary.up_compute_sum`
  and `Ordinary.up_candidates_sum`.

These are list sizes and counts of search nodes or precompression
entries. They exclude the cost of computing binary LR supports,
evaluating keys and comparing or storing individual witnesses.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open Product ThreePlane.Exchange.Algorithm

/-- Combined retained entries at a given prefix length, across centers. -/
def entryLimit (n R d : ℕ) :=
  (d * (n^2/4) + 1) * n.choose R +
  (d * (n^2/4) + 1) * 2^R +
  (d * (n^2/2) + 1) * n.choose R

/-- Combined entries entering compression, across centers and arms. -/
def candidateLimit (n R d : ℕ) :=
  d * 2^R * ((d * (n^2/4) + 1) * (n.choose R)^2) +
  d * (R+R).choose R * ((d * (n^2/4) + 1) * (2*R).choose R) +
  d * (2*R+(R+1)).choose (R+1) * ((d * (n^2/2) + 1) * (n.choose R)^2)

/-- Combined recursive calls by all three generators for one arm. -/
def armNodeLimit (n R : ℕ) :=
  (n+2) * 2^R +
  (n+2) * (R+R+1).choose (R+1) +
  (n+2) * (2*R+(R+1)+1).choose (R+1+1)

variable {ι : Type} [Fintype ι] {n : ℕ} {r : VectorZ ι n}
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {ar : ι → Arrows n L} {U : Packet ι n L}

theorem Ordinary.round_nodes [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U)
    (i : ι) :
    (∑ z ∈ trials r, armNodes (Choices.meetRule r) z i) +
    (∑ z ∈ downTrials r, armNodes (Choices.lowerRule r (dims ι n - rk (X.val ⊔ Y.val))) z i) +
    (∑ z ∈ capTrials r, armNodes (Choices.upperRule r (rk (X.val ⊓ Y.val) + rk U)) z i) ≤
      armNodeLimit n (r none).toNat :=
  Nat.add_le_add (Nat.add_le_add (o.meet_nodes_sum i) (o.down_nodes_sum q X Y i))
    (o.cap_nodes_sum q X Y u i)

variable [DecidableEq ι]

theorem Ordinary.round_entries (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (l : List ι) :
    (∑ z ∈ trials r, (compute transition transition ((meetings r).offered z) l).length) +
    (∑ z ∈ downTrials r, (compute transition transition
      ((downward r (dims ι n - rk (X.val ⊔ Y.val))).offered z) l).length) +
    (∑ z ∈ capTrials r, (compute transition transition
      ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l).length) ≤
      entryLimit n (r none).toNat l.length :=
  Nat.add_le_add (Nat.add_le_add (o.meet_compute_sum l) (o.down_compute_sum X Y l))
    (o.cap_compute_sum q X Y u l)

theorem Ordinary.round_candidates [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U)
    (l : List ι) :
    (∑ z ∈ trials r, candidates ((meetings r).offered z) l) +
    (∑ z ∈ downTrials r, candidates ((downward r (dims ι n - rk (X.val ⊔ Y.val))).offered z) l) +
    (∑ z ∈ capTrials r, candidates ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l) ≤
      candidateLimit n (r none).toNat l.length :=
  Nat.add_le_add (Nat.add_le_add (o.meet_candidates_sum l) (o.down_candidates_sum q X Y l))
    (o.cap_candidates_sum q X Y u l)

end ThreePlane.Compute.LR.DP
