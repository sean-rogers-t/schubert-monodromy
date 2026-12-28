module

public import ThreeGlobal.ExchangeLRDPPrune

/-! Two rectangular LR accumulators and an additive integer constraint. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
variable {s t : ℕ}

abbrev Arm (n : ℕ) := Fin (n+1) → ℤ

structure Ticket (n k m s t : ℕ) where
  arm : Arm n
  left : Part k m
  right : Part s t
  score : ℤ
  value : ℤ

structure State (ι : Type) (n k m s t : ℕ) where
  use : ι → Ticket n k m s t
  left : Part k m
  right : Part s t
  score : ℤ
  value : ℤ

def State.code (S : State ι n k m s t) := (S.score,key S.left,key S.right)

theorem code_iff {A B : State ι n k m s t} : A.code = B.code ↔
    A.score = B.score ∧ A.left = B.left ∧ A.right = B.right := by
  simp only [State.code,Prod.mk.injEq,key_injective.eq_iff]

def initial (ι : Type) (n k m s t : ℕ) : State ι n k m s t :=
  ⟨fun _ => ⟨0,emptyPart _ _,emptyPart _ _,0,0⟩,emptyPart _ _,emptyPart _ _,0,0⟩

abbrev Menu (ι : Type) (n k m s t : ℕ) := ι → List (Ticket n k m s t)

variable {menu : Menu ι n k m s t} {l : List ι} {S : State ι n k m s t}

structure Reach (menu : Menu ι n k m s t) (l : List ι)
    (S : State ι n k m s t) : Prop where
  valid : ∀ i ∈ l, S.use i ∈ menu i
  left : 0 < product (l.map fun i => (S.use i).left) S.left
  right : 0 < product (l.map fun i => (S.use i).right) S.right
  score : S.score = (l.map fun i => (S.use i).score).sum
  value : S.value = (l.map fun i => (S.use i).value).sum

theorem initial_ok (menu : Menu ι n k m s t) : Reach menu [] (initial ι n k m s t) := by
  constructor <;> simp [initial,product_nil,size_emptyPart]

abbrev Trans (k m : ℕ) := Part k m → Part k m → List (Part k m)

def Exact (f : Trans k m) := ∀ (l : List (Part k m)) (y z : Part k m),
  0 < product (y :: l) z ↔ ∃ x, 0 < product l x ∧ z ∈ f x y

variable [DecidableEq ι] {f : Trans k m} {g : Trans s t}

def insert (S : State ι n k m s t) (i : ι) (a : Ticket n k m s t)
    (x : Part k m) (y : Part s t) : State ι n k m s t :=
  ⟨Function.update S.use i a,x,y,a.score+S.score,a.value+S.value⟩

def advance (f : Trans k m) (g : Trans s t) (i : ι) (a : Ticket n k m s t)
    (S : State ι n k m s t) : List (State ι n k m s t) :=
  (f S.left a.left).flatMap fun x => (g S.right a.right).map (insert S i a x)

def extend (f : Trans k m) (g : Trans s t) (menu : Menu ι n k m s t) (i : ι)
    (l : List (State ι n k m s t)) : List (State ι n k m s t) :=
  compact State.code State.value ((menu i).flatMap fun a => l.flatMap (advance f g i a))

def compute (f : Trans k m) (g : Trans s t) (menu : Menu ι n k m s t) (l : List ι) :=
  l.foldr (extend f g menu) [initial ι n k m s t]

end ThreePlane.Compute.LR.DP
