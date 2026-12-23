module

public import ThreeCover.Front

/-!
Full flag coordinates on the big cell. Put the strict lower entries and
the upper triangular gauge into the same parameter array. As for flagEntries
the index order is (flag, column, row).
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

variable {L ι : Type*} [Field L] {n : ℕ}

def lower (y : ι × Fin n × Fin n → L) (i : ι) (j r : Fin n) : L :=
  if j < r then y (i,j,r) else if j = r then 1 else 0

def upper (y : ι × Fin n × Fin n → L) (i : ι) (j r : Fin n) : L :=
  if r ≤ j then y (i,j,r) else 0

def mix (y : ι × Fin n × Fin n → L) (i : ι) (j r : Fin n) : L :=
  ∑ l, lower y i l r * upper y i j l

end ThreePlane.Frame
