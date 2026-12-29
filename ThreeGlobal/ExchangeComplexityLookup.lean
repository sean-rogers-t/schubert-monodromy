module

public import ThreeGlobal.ExchangeComplexityTensor
public import ThreeGlobal.ExchangeComplexityTicketDyadic

/-! Share a full rectangle tensor across all transitions of one trial. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas

variable {k m : ℕ} {x p w y z : Part k m} {r i : Fin k}

theorem support_eq (I : Index k m) (x y : Part k m) :
    supportRow I x y =
      (bucket I.layers (size x + size y)).filter
        (fun z => 0 < coeff (build I).1 x y z) := by
  have h (u : Part k m → Bool)
      (e : supportRow I x y = (bucket I.layers (size x + size y)).filter u) :
      supportRow I x y = (bucket I.layers (size x + size y)).filter
        (fun z => 0 < coeff (build I).1 x y z) := by
    rw [e]
    refine List.filter_congr fun z hz => ?_
    have t := mem_supportRow I x y z
    rw [e,List.mem_filter,and_iff_right hz] at t
    simp only [(tensor I).1]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact t)
  have ex : ∃ u : Part k m → Bool, supportRow I x y =
      (bucket I.layers (size x + size y)).filter u := by
    rw [supportRow]
    dsimp only
    split <;> exact ⟨_,rfl⟩
  exact ex.elim h

@[noinline] def read (I : Thunk (Index k m)) (T : Thunk (Tensor × ℕ)) (x y : Part k m) :=
  match immediate x y with
  | some l => l
  | none =>
    (bucket I.get.layers (size x + size y)).filter fun z =>
      0 < coeff T.get.1 x y z

/-- Single-query specification. For compiled sharing use the prepared record below. -/
@[noinline] def step (I : Thunk (Index k m)) : DP.Trans k m :=
  read I (Thunk.mk fun _ => build I.get)

theorem step_eq (I : Thunk (Index k m)) : step I = transition := by
  funext x y
  rw [← transitionAt_eq I.get,transitionAt,step,read]
  cases immediate x y with
  | some => rfl
  | none =>
    dsimp only
    rw [oriented]
    split
    · exact (support_eq ..).symm
    rw [support_eq,Nat.add_comm (size y)]
    change (bucket I.get.layers (size x + size y)).filter
      (fun z => 0 < coeff (build I.get).1 x y z) = _
    simp only [(tensor I.get).1,binary_comm y x]

def tests (x y : Part k m) :=
  if (immediate x y).isSome then 0
  else (bucket (index k m).layers (size x + size y)).length

theorem tests_le (x y : Part k m) : tests x y ≤ Hybrid.width k m := by
  rw [tests]
  split
  · exact Nat.zero_le _
  exact Hybrid.layer_bound k m _

/-- The record is intentional. Compiling a function-valued definition alone
can put allocation of the thunk under the two query arguments. -/
@[noinline] def prep (I : Thunk (Index k m)) : Packed.Next k m :=
  ⟨read I (Thunk.mk fun _ => build I.get)⟩

def kernel : Packed.Kernel where
  step := prep
  degree := Score.Dyadic.degree
  step_eq := step_eq
  degree_eq := Score.Dyadic.degree_eq

end ThreePlane.Compute.LR.Product.Atlas
