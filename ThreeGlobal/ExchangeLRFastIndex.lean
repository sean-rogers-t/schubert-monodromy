module

public import ThreeGlobal.ExchangeLRDP
public import ThreeGlobal.ExchangeLRHybridSupport

/-! Reuse the index for each rectangle across a whole search at fixed center. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open DP
variable {s t : ℕ}

def part (x : Product.Part k m) : Product.Part k m :=
  let p := Array.ofFn x.val
  ⟨fun i => p[i.val]'(by simpa only [p,Array.size_ofFn] using i.isLt),
    by
      intro i j h
      simp only [p,Array.getElem_ofFn]
      exact x.property i j h⟩

theorem part_eq (x : Product.Part k m) : part x = x := by
  apply Subtype.ext
  funext j
  simp [part]

/-- The computed shapes of a candidate can be read by many states. -/
@[noinline] def item (u : Ticket n k m s t) : Ticket n k m s t :=
  { u with left := part u.left, right := part u.right }

theorem item_eq (u : Ticket n k m s t) : item u = u := by
  simp only [item,part_eq]

/-- The index is not forced on products decided directly by area,
a zero factor, duality or a violated bound. -/
@[noinline] def step (I : Thunk (Product.Index k m)) : Trans k m := fun x y =>
  match Product.immediate x y with
  | some zs => zs
  | none => Product.Hybrid.oriented I.get x y

theorem step_eq (I : Thunk (Product.Index k m)) :
    step I = Product.transition := by
  funext x y
  simp only [step,Product.Hybrid.oriented_eq]
  exact Product.transitionAt_eq I.get x y

variable [DecidableEq ι]

def cross (f : Trans k m) (g : Trans s t) (i : ι) (a : Ticket n k m s t)
    (S : State ι n k m s t) : List (State ι n k m s t) :=
  let right := Thunk.mk fun _ => g S.right a.right
  (f S.left a.left).flatMap fun x => right.get.map (DP.insert S i a x)

theorem cross_eq (f : Trans k m) (g : Trans s t) :
    cross (ι := ι) (n := n) f g = DP.advance f g := rfl


def best (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  let first := Thunk.mk fun _ => Product.index k m
  let second := Thunk.mk fun _ => Product.index s t
  let v := l.foldr (fun i states =>
    compact State.code State.value ((menu i).flatMap fun a =>
      states.flatMap (cross (step first) (step second) i (item a)))) [initial ι n k m s t]
  (v.filter (fun z => z.score = d)).argmax State.value

theorem best_eq (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :
    best menu l d = pick menu l d := by
  simp only [best,step_eq,cross_eq,item_eq]
  rfl

variable {d : ℕ}

def select (T : Task ι n) (e : Fin d ≃ ι) (c : ℤ) : Option (VectorZ ι n) :=
  if T.first.center c ∧ T.second.center c then
    (best (T.offered c) (DP.labels e) (T.total c)).map (T.emit c)
  else none

theorem select_eq (T : Task ι n) (e : Fin d ≃ ι) : select T e = T.select e := by
  funext c
  simp only [select,best_eq,Task.select]

end ThreePlane.Compute.LR.Fast
