module

public import ThreeGlobal.ExchangeComplexitySeparationRun
public import ThreeGlobal.ExchangeComplexitySeparationLower
public import ThreeGlobal.ExchangeComplexityThreshold

/-!
# A visited trial on the unsimplified family

The public dispatcher reaches the packed solver on the original labels.
Its degree exceeds the certificate cutoff, its fuel permits reduction,
and its first descending meeting search invokes the packed fold at two.
The resulting log includes only the right bucket entries requested
there, with zero charge whenever the left support was empty.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
open Entrance (raw)
open Product.Atlas.Family (floorBill raw_length read_raw threshold)

variable {k m B t : ℕ}

theorem kernel_degree (kernel : Packed.Kernel) (hk : 5 ≤ k) (hm : k+2*B ≤ m) (wide : 9 ≤ m) :
    65536 < kernel.degree (Product.ofShape (Entrance.shape hk hm) (Equiv.refl _)) := by
  rw [kernel.degree_eq,Product.Hybrid.degree_eq,read_raw hk hm]
  exact threshold hk hm wide

theorem visited (kernel : Packed.Kernel) (hk : 5 ≤ k) (hm : k+2*B ≤ m) (wide : 9 ≤ m)
    (room : 2*t ≤ B) :
    let v := observe kernel (Entrance.shape hk hm) (Equiv.refl _)
    v.1.map Prod.fst = (List.range (k-2+1)).reverse.map Nat.cast ∧
      ∃ c, (2,c) ∈ v.1 ∧ floorBill k t ≤ c := by
  let s := Entrance.shape hk hm
  let e := Equiv.refl (Fin (raw k m B).length)
  let x := initial e (ranks (heights s) k)
  have labels : 3 < (raw k m B).length := by
    rw [raw_length]
    have := Entrance.singles hk hm
    omega
  have big := kernel_degree kernel hk hm wide
  refine ⟨observe_fst kernel s (by omega) hm labels big, (measured kernel e x 2).1, ?_, ?_⟩
  · rw [observe_log kernel s (by omega) hm labels big,recorded_eq]
    exact List.mem_map.mpr ⟨2,(raw_two kernel s (by omega) hm).1,rfl⟩
  have guard := (raw_two kernel s (by omega) hm).2.1
  have inner := (raw_best kernel s (by omega) hm).2.1
  rw [measured_fst kernel e guard inner,initial_eq]
  exact raw_scans hk hm s room

/-- The rank solver executed by the selected route, with a log of the
first meeting. This bypasses only the dispatcher branches already proved
inactive on the given list. -/
def witnessed (hk : 5 ≤ k) (hm : k+2*B ≤ m) :=
  observe (Complexity.Joint.kernel (Complexity.Joint.choose k m (raw k m B).length))
    (Entrance.shape hk hm) (Equiv.refl _)

theorem witnessed_snd (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    (witnessed hk hm).2 = Complexity.Joint.solve k m (raw k m B) := by
  rw [witnessed,observe_snd,Entrance.solve hk hm]

/-- One record per visited center, including at least the claimed
number of right bucket tests at center two. -/
theorem actual (hk : 5 ≤ k) (hm : k+2*B ≤ m) (wide : 9 ≤ m) (room : 2*t ≤ B) :
    let v := witnessed hk hm
    v.2 = Complexity.Joint.solve k m (raw k m B) ∧
      v.1.map Prod.fst = (List.range (k-2+1)).reverse.map Nat.cast ∧
        ∃ c, (2,c) ∈ v.1 ∧ floorBill k t ≤ c :=
  ⟨witnessed_snd hk hm, visited _ hk hm wide room⟩

end ThreePlane.Compute.LR.Separation
