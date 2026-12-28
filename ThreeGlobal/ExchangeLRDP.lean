module

public import ThreeGlobal.ExchangeLRDPRank

/-! Monodromy from two LR supports and one Euler score per processed prefix. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}

/-- Store a dense copy of a rank just once. A recursive cut may otherwise
re-evaluate every preceding arm optimization at each vertex. -/
def cache (e : Fin d ≃ ι) (r : VectorZ ι n) : VectorZ ι n :=
  let a := Array.ofFn (fun j => Array.ofFn (fun t => r (some (e j,t))))
  let c := r none
  fun v => match v with
  | none => c
  | some (i,t) =>
    let u := a[(e.symm i).val]'(by simp only [a,Array.size_ofFn]; exact Fin.isLt _)
    u[t.val]'(by simp only [u,a,Array.getElem_ofFn,Array.size_ofFn]; exact Fin.isLt _)

omit [Fintype ι] [Encodable ι] [DecidableEq ι] in
theorem cache_eq (e : Fin d ≃ ι) (r : VectorZ ι n) : cache e r = r := by
  funext v
  rcases v with _|⟨i,t⟩
  · rfl
  simp [cache]

def steps (e : Fin d ≃ ι) (n : ℕ) : Engine.Search ι n where
  meet r := cache e (meeting e (cache e r))
  low r c := cache e (low e (cache e r) (cache e c))
  high r w := cache e (high e (cache e r) (cache e w))

theorem outputs (e : Fin d ≃ ι) : Repeat.Correct (steps e n) := by
  constructor
  intro K L _ _ _ _ _ ar r b q p h m X Y g U R w
  have o : Ordinary r := ⟨Pure.complex_copy q X,p,h⟩
  simp only [steps,cache_eq]
  exact ⟨near o e q m g,down o e q (H := X) w.low,up o e q (H := X) w.high⟩

def fromPartitions (k m : ℕ) (l : List (List ℕ)) : Answer :=
  Repeat.fromPartitionsWith k m l (steps (Equiv.refl _) (k+m))

theorem fromPartitions_eq (k m : ℕ) (l : List (List ℕ)) :
    fromPartitions k m l = Compute.classify k m l :=
  Repeat.fromPartitionsWith_eq k m l _ (outputs _)

end ThreePlane.Compute.LR.DP
