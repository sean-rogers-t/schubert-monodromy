module

public import ThreeGlobal.ExchangeComplexitySuffixScan
public import ThreeGlobal.ExchangeComplexityTicketCost

/-!
# Right-hand bucket tests for the packed fold

The right transition is lazy. Count one ordered bucket only when the
left support is nonempty and the right transition has no immediate
answer. In both public kernels this is the length of the final filter.
Here the counter is attached to the very same pair of lists used to
emit states, and projecting the annotated fold recovers Packed.best.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation
open DP Product Product.Atlas Product.Atlas.Suffix

variable {ι : Type} {n k m R B : ℕ}

/-- Number of right bucket entries requested by a single crossing. -/
def reads (a : Ticket n k m R B) (S : State ι n k m R B) :=
  if (transition S.left a.left).isEmpty then 0 else tests S.right a.right

variable [DecidableEq ι]

/-- Right bucket requests over the packed states before each extension. -/
def scans (menu : Menu ι n k m R B) : List ι → ℕ
  | [] => 0
  | i :: l =>
    let v := states menu l
    ((Packed.pack menu i).map fun a => (v.map (reads a)).sum).sum + scans menu l

abbrev Batch (ι : Type) (n k m R B : ℕ) := List (State ι n k m R B) × ℕ

/-- Keep the support guard and the shared right thunk of Fast.cross.
Read the bucket length through the same index as the right kernel. -/
def cross (f : Trans k m) (g : Trans R B) (I : Thunk (Index R B)) (i : ι)
    (a : Ticket n k m R B) (S : State ι n k m R B) : Batch ι n k m R B :=
  let right := Thunk.mk fun _ => g S.right a.right
  let left := f S.left a.left
  let out := left.flatMap fun x => right.get.map (DP.insert S i a x)
  let charge := if left.isEmpty then 0 else
    if (immediate S.right a.right).isSome then 0
    else (bucket I.get.layers (size S.right + size a.right)).length
  (out,charge)

theorem cross_eq (i : ι) (a : Ticket n k m R B) (S : State ι n k m R B) :
    cross transition transition (Thunk.mk fun _ => index R B) i a S =
      (advance transition transition i a S, reads a S) := rfl

def extend (f : Trans k m) (g : Trans R B) (I : Thunk (Index R B)) (menu : Menu ι n k m R B)
    (i : ι) (prev : Batch ι n k m R B) : Batch ι n k m R B :=
  let groups := (Packed.pack menu i).map fun a =>
    let pairs := prev.1.map (cross f g I i (Fast.item a))
    (pairs.flatMap Prod.fst,(pairs.map Prod.snd).sum)
  (Score.compact Score.code Score.objective (groups.flatMap Prod.fst),
    (groups.map Prod.snd).sum + prev.2)

theorem fold_eq (menu : Menu ι n k m R B) (l : List ι) :
    l.foldr (extend transition transition (Thunk.mk fun _ => index R B) menu)
      ([initial ι n k m R B],0) = (states menu l,scans menu l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih,scans]
    simp only [extend,Fast.item_eq,List.flatMap_map,List.map_map,Function.comp_def,cross_eq]
    rfl

/-- Instrumented counterpart of Packed.best, with the two preparations
outside the fold. -/
def counted (kernel : Packed.Kernel) (menu : Menu ι n k m R B) (l : List ι) (d : ℤ) :=
  let first := kernel.step (Thunk.mk fun _ => index k m)
  let I := Thunk.mk fun _ => index R B
  let second := kernel.step I
  let v := l.foldr (extend first.query second.query I menu) ([initial ι n k m R B],0)
  ((v.1.filter (fun z => z.score = d)).argmax State.value,v.2)

theorem counted_eq (kernel : Packed.Kernel) (menu : Menu ι n k m R B) (l : List ι) (d : ℤ) :
    counted kernel menu l d = (Packed.best kernel menu l d,scans menu l) := by
  simp only [counted,kernel.step_eq,fold_eq,Packed.best_eq]
  rfl

end ThreePlane.Compute.LR.Separation
