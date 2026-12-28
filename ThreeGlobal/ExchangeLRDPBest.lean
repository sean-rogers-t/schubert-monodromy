module

public import ThreeGlobal.ExchangeLRDPComplete
public import ThreeGlobal.ExchangeLRProductTransition

/-! An optimal witness at prescribed Euler score after simultaneous multiplication of both products. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
variable {s t : ℕ} {menu : Menu ι n k m s t} {l : List ι} {S : State ι n k m s t}
  [DecidableEq ι] {d : ℤ}

def arena (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  (compute transition transition menu l).filter (fun z => z.score = d)

def pick (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  (arena menu l d).argmax State.value

theorem pick_ok (nd : l.Nodup) (h : pick menu l d = some S) :
    Reach menu l S ∧ S.score = d := by
  have e : S ∈ (arena menu l d).argmax State.value := by rw [← pick,h]; rfl
  obtain ⟨mem,he⟩ := List.mem_filter.mp (List.argmax_mem e)
  exact ⟨sound extend_support extend_support nd mem, of_decide_eq_true he⟩

theorem pick_best (h : Reach menu l S) (e : S.score = d) :
    ∃ Q, pick menu l d = some Q ∧ S.value ≤ Q.value := by
  obtain ⟨R,hR,he,le⟩ := complete extend_support extend_support h
  have mem : R ∈ arena menu l d := List.mem_filter.mpr
    ⟨hR,decide_eq_true ((code_iff.mp he).1.trans e)⟩
  cases eq : pick menu l d with
  | none =>
    unfold pick at eq
    rw [List.argmax_eq_none.mp eq] at mem
    contradiction
  | some Q =>
    exact ⟨Q,rfl,le.trans (List.le_of_mem_argmax mem
      (show Q ∈ pick menu l d by rw [eq]; rfl))⟩

end ThreePlane.Compute.LR.DP
