import ThreeGlobal.ExchangeLRAnswer

/-!
# Independent LR output controls

Compile this consumer to check the executable programs case by case. Regenerate
the fixture with `python -B checks/verify_lr_independent.py --fixture`. Its
entries are exact decimal degrees and coefficients in enumeration order.
`--cases` expands the inputs and expected results as line-delimited JSON.
-/

namespace LRIndependent

open ThreePlane.Compute (Answer InputError)
open ThreePlane.Compute.LR (solveRows solveCols)
open ThreePlane.Compute.LR.Product (fromPartitions Part key parts run atPart coefficient)

private abbrev Labels := List (List ℕ)

-- Enumerate by the bottom row first. This also controls the production
-- enumeration and the row order used by keys in the coefficient table.
private def box : ℕ → ℕ → Labels
  | 0, _ => [[]]
  | k+1, m => (box k m).flatMap fun u =>
    ((List.range (m+1)).filter fun a => u.headD 0 ≤ a).map (· :: u)

-- Strictly positive input weights make the area a sufficient recursion bound.
private def multisets : ℕ → ℕ → Labels → List Labels
  | _, 0, _ => [[]]
  | 0, _+1, _ => []
  | n+1, b+1, xs => xs.zipIdx.flatMap fun (x,i) =>
    if x.sum ≤ b+1 then
      (multisets n (b+1-x.sum) (xs.drop i)).map (x :: ·)
    else []

private def parse (chunks : List String) : Except String (List ℕ) := do
  let some numbers := ((String.intercalate " " chunks).splitOn " ").mapM String.toNat?
    | throw "Unreadable independent LR fixture"
  return numbers

private def describeError : InputError → String
  | .area a b => s!"area {a} {b}"
  | .height i a b => s!"height {i} {a} {b}"
  | .width i j a b => s!"width {i} {j} {a} {b}"
  | .increase i j h a b => s!"increase {i} {j} {h} {a} {b}"

private def describe : Answer → String
  | .zero => "zero"
  | .positive d xs => s!"positive {d} {xs.map fun z => [z.1,z.2]}"
  | .invalid e => describeError e

private def expected (d : ℕ) : Answer :=
  match d with
  | 0 => .zero
  | 1 => .positive 1 []
  | _ => .positive d [(d,1)]

private def scans (k m : ℕ) (l : Labels) (want : Answer) : Except String Unit := do
  let solution := ThreePlane.Compute.LR.algorithm k m l
  unless solution == want do
    throw s!"LR.algorithm {k} {m} {l} expected {describe want}, got {describe solution}"
  if k = 2 then
    let got := solveRows m l
    unless got == want do
      throw s!"solveRows {m} {l} expected {describe want}, got {describe got}"
  if m = 2 then
    let got := solveCols k l
    unless got == want do
      throw s!"solveCols {k} {l} expected {describe want}, got {describe got}"

private def raw (k m : ℕ) (l : Labels) (want : Except InputError ℕ) : Except String Unit := do
  let got := fromPartitions k m l
  let result := fun (a : Except InputError ℕ) => match a with
    | .ok d => toString d
    | .error e => describeError e
  match got, want with
  | .ok a, .ok b => if a == b then return
  | .error a, .error b => if a == b then return
  | _, _ => pure ()
  throw s!"fromPartitions {k} {m} {l} expected {result want}, got {result got}"

private def trim (u : List ℕ) : List ℕ := (u.reverse.dropWhile (· == 0)).reverse

private def transpose (m : ℕ) (l : Labels) : Labels :=
  l.map fun u => (List.range m).map fun j => u.countP (fun a => j < a)

private def batch (k m : ℕ) (chunks : List String)
    (check : Labels → ℕ → Except String Unit) : Except String Unit := do
  let xs := multisets (k*m) (k*m) ((box k m).drop 1)
  let ds ← parse chunks
  unless xs.length == ds.length do
    throw s!"{k}x{m} expected {ds.length} multisets, got {xs.length}"
  for l in xs, d in ds do
    check l d

private def rows (k m : ℕ) (chunks : List String) : Except String Unit :=
  batch k m chunks fun l d => do
    let t := transpose m l
    for (a,b,xs) in [(k,m,l),(m,k,t)] do
      scans a b xs (expected d)
      scans a b ([] :: xs.reverse.map trim ++ [[]]) (expected d)
      if m ≤ 5 then raw a b xs (.ok d)

private def top (k m : ℕ) (chunks : List String) : Except String Unit :=
  batch k m chunks fun l d => do
    raw k m l (.ok d)
    raw m k ([] :: ((transpose m l).reverse.map trim) ++ [[]]) (.ok d)

private def lookup {k m : ℕ} (ps : List (Part k m)) (u : List ℕ) :
    Except String (Part k m) := do
  let some x := ps.find? (fun x => key x == u) | throw s!"parts {k} {m} missing {u}"
  return x

private def term (k m : ℕ) (l : Labels) (z : List ℕ) (d : ℕ) : Except String Unit := do
  let read := lookup (parts k m)
  let got := coefficient (← l.mapM read) (← read z)
  unless got == d do
    throw s!"coefficient {k}x{m} {l} -> {z} expected {d}, got {got}"

private def pairs (k m : ℕ) (chunks : List String) : Except String Unit := do
  let allParts := parts k m
  let ps ← (box k m).mapM (lookup allParts)
  unless ps.length == allParts.length do throw s!"parts {k} {m} count differs"
  let mut rest ← parse chunks
  for x in ps do
    for y in ps do
      let v := run [x,y]
      let signed := ThreePlane.Compute.LR.Product.Create.accumulate [x,y]
      let mixed := ThreePlane.Compute.LR.Product.Hybrid.accumulate [x,y]
      for z in ps do
        let mut d := 0
        if (key x).sum + (key y).sum == (key z).sum then
          let c :: cs := rest | throw s!"Missing {k}x{m} coefficient"
          rest := cs
          d := c
          let got := coefficient [x,y] z
          unless got == d do
            throw s!"coefficient {k}x{m} {key x} {key y} -> {key z} expected {d}, got {got}"
        unless atPart signed.data z == d && atPart mixed.data z == d do
          throw s!"signed or adaptive coefficient {k}x{m} {key x} {key y} -> {key z} expected {d}"
        let got := atPart v.data z
        unless got == d do
          throw s!"run {k}x{m} {key x} {key y} -> {key z} expected {d}, got {got}"
  unless rest.isEmpty do throw s!"Extra {k}x{m} coefficients"

private def invalid (k m : ℕ) (l : Labels) (e : InputError) : Except String Unit := do
  raw k m l (.error e)
  scans k m l (.invalid e)

private def boundary : Except String Unit := do
  for (k,m) in [(2,5),(5,2),(2,2)] do
    invalid k m [[],List.replicate (k+1) 0] (.height 1 (k+1) k)
    invalid k m [[],[m+1]] (.width 1 0 (m+1) m)
    invalid k m [[],[1,m+1]] (.increase 1 0 1 1 (m+1))
    invalid k m [] (.area 0 (k*m))
    invalid k m [List.replicate k m,[1]] (.area (k*m+1) (k*m))
  invalid 4 2 [[1],[0,0,1],[3]] (.increase 1 0 2 0 1)
  invalid 0 0 [[0]] (.height 0 1 0)
  let d := 2622127042276492108820
  scans 2 40 (List.replicate 80 [1]) (expected d)
  scans 40 2 (List.replicate 80 [1]) (expected d)
  raw 4 5 [[3,2,1],[],[4,3,1,0],[3,2,1]] (.ok 4)

-- Mutated expected values must be detected, including a correct degree
-- paired with an incorrect action and an error in a diagnostic position.
#guard (scans 2 2 [[1],[1],[1],[1]] (.positive 2 [])).isOk == false
#guard (scans 3 2 [[2,2,2]] .zero).isOk == false
#guard (raw 3 4 [[],[5]] (.error (.width 0 0 5 4))).isOk == false
#guard (term 3 4 [[2,1,0],[2,1,0]] [3,2,1] 1).isOk == false

-- Begin fixture generated by checks/verify_lr_independent.py
private def fixture : Except String Unit := do
  rows 2 0 [
    "1"]
  rows 2 1 [
    "1 1"]
  rows 2 2 [
    "2 1 1 1 1 0 1 1"]
  rows 2 3 [
    "5 3 2 1 2 2 1 1 1 1 1 1 0 1 1 1 1 0 1 0 1 0 1 0 1 1 1"]
  rows 2 4 [
    "14 9 5 4 5 6 3 1 2 3 2 3 3 1 2 1 2 4 2 1 1 2 1 2 1 0 1 1 1 2 1 1 2 2 1 1 1 1 1 0 1 0 0 1 0 1",
    "1 1 1 3 1 1 1 1 1 1 1 0 0 1 0 1 1 0 1 0 1 0 1 0 0 0 1 0 1 1 0 1 0 1 1 0 1 1"]
  rows 2 5 [
    "42 28 14 14 14 19 9 5 5 9 5 10 9 4 1 5 4 5 13 6 4 3 6 3 6 4 1 2 3 2 5 1 3 2 7 6 3 1 3 3 3 3",
    "1 3 1 1 0 2 1 2 3 2 1 2 9 4 3 2 4 2 4 3 1 1 2 1 3 1 2 1 2 1 1 2 1 2 0 1 0 0 1 1 1 2 0 1 1 1",
    "2 2 1 1 1 1 5 4 2 1 2 2 2 2 1 2 1 1 0 1 1 1 2 1 1 1 2 2 1 0 1 0 1 1 1 0 1 0 1 0 0 0 0 1 0 1",
    "1 1 0 1 2 0 1 1 1 1 0 1 1 6 3 2 1 3 1 3 2 1 1 1 1 2 1 1 1 1 1 1 1 1 1 0 1 0 0 0 1 0 1 0 1 0",
    "1 1 1 1 0 1 0 1 1 1 1 1 0 0 1 0 1 0 1 0 1 0 0 0 0 1 0 0 1 0 0 0 1 0 1 1 0 0 1 0 1 1 0 1 0 1",
    "1 1 0 1 0 1 0 1 0 0 0 1 1 1"]
  rows 2 6 [
    "132 90 42 48 42 62 28 20 14 28 14 34 28 14 6 14 14 14 43 19 15 9 19 9 20 14 5 1 5 9 5 14 5 9",
    "5 24 19 10 5 9 10 9 10 4 10 4 5 1 5 4 5 9 5 1 4 5 30 13 11 6 13 6 14 10 4 1 3 6 3 9 4 6 3 6",
    "4 4 6 4 6 1 4 1 1 0 2 3 2 5 1 3 2 4 5 6 3 2 1 3 2 17 13 7 4 6 7 6 7 3 7 3 4 1 3 3 3 6 3 1 3",
    "3 8 6 3 1 1 3 1 4 3 3 1 3 1 3 1 0 1 0 0 2 1 2 3 2 0 1 2 5 1 3 2 3 3 1 2 1 2 21 9 8 4 9 4 10",
    "7 3 1 2 4 2 6 3 4 2 4 3 3 4 3 4 1 3 1 1 0 1 2 1 3 1 2 1 3 3 4 2 1 1 2 1 4 2 4 2 3 1 1 2 1 3",
    "1 1 2 1 2 1 0 1 0 1 2 1 0 2 0 1 0 0 0 0 1 1 1 2 0 1 1 1 2 2 1 1 0 1 1 3 2 0 1 2 1 2 1 2 1 0",
    "1 1 2 1 1 12 9 5 3 4 5 4 5 2 5 2 3 1 2 2 2 4 2 1 2 2 6 4 2 1 1 2 1 3 2 2 1 2 1 2 1 0 1 0 0 1",
    "1 1 2 1 0 1 1 3 1 2 1 2 2 1 1 1 1 2 2 2 2 2 2 1 2 1 1 0 0 1 0 1 1 1 0 2 1 2 1 0 1 1 0 2 1 0",
    "1 0 1 0 1 1 0 1 0 0 0 0 1 0 0 0 0 0 1 0 1 1 1 0 0 1 2 0 1 1 1 1 0 1 0 1 1 2 2 1 1 0 1 1 0 1",
    "1 1 1 0 0 0 0 1 1 1 1 15 6 6 3 6 3 7 5 2 1 1 3 1 4 2 3 1 3 2 2 3 2 3 1 2 1 1 0 1 1 1 2 1 1 1",
    "2 2 3 1 1 1 1 1 3 1 3 1 2 1 1 1 1 2 1 1 1 1 1 1 0 1 0 1 1 1 0 1 0 1 0 0 0 0 0 1 0 1 0 1 0 1",
    "1 1 1 0 0 1 0 2 1 0 1 1 1 1 1 1 1 0 1 0 1 1 0 4 2 1 1 1 1 1 2 1 1 1 1 1 1 1 0 1 0 0 0 1 0 1",
    "0 0 1 0 1 1 1 0 1 1 1 0 1 0 1 1 1 1 1 0 0 0 0 0 1 0 0 1 0 1 0 0 1 0 0 1 0 0 0 0 0 1 0 0 1 0",
    "0 0 0 0 0 0 1 0 1 1 0 0 1 0 1 1 0 1 0 0 1 1 1 0 0 1 0 1 0 1 0 0 0 1 1 0 1 2 0 1 1 1 1 0 1 0",
    "1 1 1 0 0 1 0 0 1 0 1 0 0 0 1 0 0 1 0 1 1 0 1 1"]
  rows 2 7 [
    "429 297 132 165 132 207 90 75 42 90 42 117 90 48 27 42 48 42 145 62 55 28 62 28 69 48 20 7",
    "14 28 14 42 20 28 14 83 62 34 21 28 34 28 35 14 34 14 20 6 1 14 14 14 28 14 6 14 14 102 43",
    "40 19 43 19 49 34 15 6 9 19 9 28 15 19 9 20 15 14 20 14 20 5 15 5 6 1 5 9 5 14 5 9 5 14 14",
    "19 9 1 5 5 9 5 59 43 24 16 19 24 19 25 10 24 10 15 5 1 9 10 9 19 9 5 10 9 29 20 10 5 4 10 4",
    "14 10 10 4 10 5 10 5 1 5 1 1 0 5 4 5 9 5 1 4 5 14 5 9 5 10 9 4 5 1 4 5 72 30 29 13 30 13 35",
    "24 11 5 6 13 6 19 11 13 6 14 11 10 14 10 14 4 11 4 5 1 3 6 3 9 4 6 3 10 9 13 6 1 3 4 6 3 15",
    "6 14 6 10 4 1 4 6 4 10 4 4 6 4 6 4 1 4 1 5 6 4 1 6 1 4 1 0 1 0 0 2 3 2 5 1 3 2 4 5 6 3 0 2 1",
    "3 2 9 5 1 4 5 4 6 3 6 4 1 3 2 5 1 3 2 42 30 17 12 13 17 13 18 7 17 7 11 4 1 6 7 6 13 6 4 7 6",
    "21 14 7 4 3 7 3 10 7 7 3 7 4 7 4 1 4 1 1 0 3 3 3 6 3 1 3 3 9 4 6 3 7 6 3 3 1 3 3 8 7 6 8 6 8",
    "3 7 3 4 1 1 3 1 4 3 3 1 6 4 7 3 1 1 3 3 1 6 3 1 1 3 1 4 1 3 3 1 3 0 1 0 1 3 1 0 0 1 0 0 0 0",
    "2 1 2 3 2 0 1 2 5 1 3 2 3 3 1 2 0 1 2 4 5 6 3 0 2 1 3 2 1 3 3 3 3 1 1 0 1 2 3 2 1 2 51 21 21",
    "9 21 9 25 17 8 4 4 9 4 13 8 9 4 10 8 7 10 7 10 3 8 3 4 1 2 4 2 6 3 4 2 7 6 9 4 1 2 3 4 2 11",
    "4 10 4 7 3 1 3 4 3 7 3 3 4 3 4 3 1 3 1 4 4 3 1 4 1 3 1 0 1 0 0 1 2 1 3 1 2 1 3 3 4 2 0 1 1 2",
    "1 6 3 1 3 3 3 4 2 4 3 1 2 1 3 1 2 1 13 8 4 3 2 4 2 6 4 4 2 4 3 4 3 1 3 1 1 0 1 2 1 3 1 1 2 1",
    "4 3 3 1 4 3 2 1 1 2 1 4 2 4 2 3 1 0 1 0 1 2 1 0 3 1 3 1 1 0 2 1 0 2 1 0 1 0 1 0 2 1 0 2 0 0",
    "0 0 1 0 0 0 0 0 1 1 1 2 0 1 1 1 2 2 1 0 1 0 1 1 3 2 0 1 2 1 2 1 2 1 0 1 1 2 0 1 1 5 1 3 2 3",
    "3 1 2 0 1 2 4 2 0 1 1 2 1 1 2 1 2 1 0 0 0 1 0 1 1 1 2 2 1 1 1 1 30 21 12 9 9 12 9 13 5 12 5",
    "8 3 1 4 5 4 9 4 3 5 4 15 10 5 3 2 5 2 7 5 5 2 5 3 5 3 1 3 1 1 0 2 2 2 4 2 1 2 2 6 3 4 2 5 4",
    "2 2 1 2 2 6 5 4 6 4 6 2 5 2 3 1 1 2 1 3 2 2 1 4 3 5 2 1 1 2 2 1 4 2 1 1 2 1 3 1 2 2 1 2 0 1",
    "0 1 2 1 0 0 1 0 0 0 0 1 1 1 2 1 0 1 1 3 1 2 1 2 2 1 1 0 1 1 3 3 4 2 0 1 1 2 1 1 2 2 2 2 1 1",
    "0 1 1 2 1 1 1 7 2 6 2 4 2 1 2 2 2 4 2 2 2 2 2 2 1 2 1 3 2 2 1 2 1 2 1 0 1 0 0 0 1 0 1 1 1 0",
    "2 1 2 1 0 0 1 1 0 3 1 1 2 1 2 2 1 2 2 1 1 0 1 1 1 0 2 2 2 2 1 2 1 1 0 0 1 0 1 0 1 1 0 1 2 1",
    "0 2 1 1 0 1 1 0 2 1 0 0 0 0 1 0 0 1 0 1 0 1 0 1 0 0 1 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1 0 1 1",
    "1 0 0 1 2 0 1 1 1 1 0 1 0 0 1 1 2 2 1 0 1 0 1 1 0 1 1 1 1 0 0 0 0 1 1 1 0 1 3 2 0 1 2 1 2 1",
    "2 1 0 1 1 2 0 1 1 2 2 1 1 0 1 1 0 0 1 1 0 1 1 0 0 0 0 1 0 0 1 0 1 1 1 1 0 1 1 36 15 15 6 15",
    "6 18 12 6 3 3 6 3 9 6 6 3 7 6 5 7 5 7 2 6 2 3 1 1 3 1 4 2 3 1 5 4 6 3 1 1 2 3 1 8 3 7 3 5 2",
    "1 2 3 2 5 2 2 3 2 3 2 1 2 1 3 3 2 1 3 1 2 1 0 1 0 0 1 1 1 2 1 1 1 2 2 3 1 0 1 1 1 1 4 2 1 2",
    "2 2 3 1 3 2 1 1 1 2 1 1 1 9 6 3 2 1 3 1 4 3 3 1 3 2 3 2 1 2 1 1 0 1 1 1 2 1 1 1 1 3 2 2 1 3",
    "2 1 1 1 1 1 3 1 3 1 2 1 0 1 0 1 1 1 0 2 1 2 1 1 0 1 1 0 1 1 0 1 0 1 0 1 1 0 1 0 0 0 0 1 0 0",
    "0 0 0 0 1 0 1 0 1 0 1 1 1 1 0 0 0 1 0 2 1 0 1 1 1 1 1 1 1 0 1 0 1 0 1 0 3 1 2 1 2 2 1 1 0 1",
    "1 3 1 0 1 1 1 1 1 1 1 1 1 0 0 0 0 0 1 0 1 1 1 1 0 1 0 4 3 2 4 2 4 1 3 1 2 1 1 1 1 2 1 1 1 2",
    "2 3 1 1 1 1 1 1 2 1 1 1 1 1 2 1 1 1 1 1 0 1 0 1 1 1 0 0 1 0 0 0 0 0 1 0 1 0 0 1 0 1 1 1 0 1",
    "1 1 0 0 1 0 2 1 2 1 0 0 1 1 0 1 1 1 1 1 1 1 0 1 0 1 0 1 0 1 1 1 1 1 2 1 1 1 1 1 1 1 0 1 0 0",
    "0 0 0 0 1 0 0 1 0 1 0 0 0 1 0 0 1 0 1 1 0 1 1 0 1 1 1 0 0 0 1 0 0 1 1 1 1 0 0 0 0 0 0 1 0 0",
    "0 1 0 0 1 0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0 1 1 0 0 1 0 1",
    "1 0 0 1 0 0 1 1 1 0 0 1 0 1 0 1 0 0 0 1 1 0 0 1 2 0 1 1 1 1 0 1 0 0 1 1 1 0 0 0 1 0 0 1 0 1",
    "0 0 0 0 1 0 0 1 0 1 1 0 1 0 1 1 2 2 1 0 1 0 1 1 0 1 1 1 1 0 0 0 0 1 1 1 0 1 1 1 1 1 1 0 1 0",
    "1 0 1 0 1 0 0 1 0 0 0 1 0 0 1 0 0 0 0 0 1 1 0 0 1 0 0 1 0 1 0 1 0 0 0 1 1 1"]
  top 0 0 [
    "1"]
  top 0 4 [
    "1"]
  top 4 0 [
    "1"]
  top 1 5 [
    "1 1 1 1 1 1 1"]
  top 3 3 [
    "42 21 21 5 16 5 11 10 11 5 6 5 3 8 2 2 8 3 3 2 3 6 5 5 3 3 2 1 2 0 6 2 3 3 6 2 1 1 2 1 2 4 1",
    "1 4 1 2 1 1 1 1 1 0 4 2 1 1 2 2 2 2 0 1 1 1 1 3 3 2 2 1 1 1 1 0 3 1 2 1 3 1 1 0 1 0 0 1 0 1",
    "0 0 3 1 1 2 3 1 0 1 1 1 1 1 1 1 1 0 0 1 0 0 1 1 1 1 2 1 1 2 0 1 1 0 0 1 0 0 2 1 1 0 1 1 1 1",
    "0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 2 1 0 1 1 1 1 1 0 0 1 0 1 2 1 0 0 1 0 1 0 0 0 1 0 0 0 1",
    "0 1 0 1 1"]
  top 3 4 [
    "462 252 210 84 168 42 140 112 14 98 70 56 42 49 91 21 35 77 21 14 35 21 21 79 61 9 51 40 30",
    "21 19 30 5 5 47 30 26 21 61 16 9 10 5 5 16 5 29 50 11 20 41 10 9 20 11 10 4 15 15 10 5 5 0",
    "36 11 5 15 10 11 25 20 16 5 6 4 5 5 6 5 45 34 6 27 23 16 11 12 17 3 3 24 17 14 10 33 8 6 6 2",
    "3 8 2 7 13 2 4 8 3 2 1 2 3 2 0 23 13 12 11 28 8 3 4 3 2 8 3 5 12 8 8 12 8 5 0 6 6 3 1 2 3 5",
    "3 2 3 17 28 6 12 22 5 6 11 6 5 3 8 9 5 3 3 0 19 5 3 9 5 5 14 11 8 3 3 3 2 3 3 2 6 6 1 1 7 6",
    "5 2 11 2 3 3 0 1 2 0 2 0 1 2 0 0 17 6 2 6 5 6 11 9 8 2 3 1 3 2 3 3 22 6 3 3 2 2 6 2 3 6 3 2",
    "2 0 3 3 3 3 0 1 1 0 2 1 2 3 1 2 1 26 19 4 15 13 9 6 7 10 2 2 12 10 7 5 18 4 4 3 1 2 4 1 5 7",
    "1 3 4 2 1 1 1 2 1 0 12 7 7 5 15 4 2 3 1 1 4 1 3 7 4 4 7 4 3 0 4 3 2 1 1 1 2 2 1 1 2 2 4 1 1",
    "1 0 6 1 1 4 1 1 5 4 2 1 1 2 0 1 1 0 0 1 1 1 0 2 0 1 1 0 0 0 0 11 6 5 6 13 4 1 1 2 1 4 2 2 5",
    "4 4 5 4 2 0 2 3 1 0 1 2 3 1 1 2 9 7 6 2 2 1 2 2 2 2 2 2 0 1 2 0 1 2 0 0 1 0 1 1 2 1 2 2 1 0",
    "1 0 1 0 1 1 0 2 1 1 1 2 1 1 10 16 3 7 12 3 4 6 3 3 2 5 5 3 2 2 0 10 2 2 5 3 2 8 6 4 2 1 2 1",
    "2 1 1 3 4 1 1 3 4 2 1 6 1 2 1 0 1 1 0 1 0 1 1 0 0 9 3 1 4 2 3 6 5 4 1 2 1 1 1 2 1 12 3 2 2 1",
    "1 3 1 2 3 2 1 1 0 2 1 2 2 0 1 0 0 1 0 1 1 1 1 0 3 2 0 2 1 1 0 1 0 1 0 0 4 2 3 1 5 1 1 2 0 0",
    "1 0 1 3 1 1 3 1 1 0 2 1 1 1 0 0 0 1 0 0 0 0 1 0 0 1 0 0 1 1 0 0 0 1 0 0 0 0 8 3 1 2 3 3 5 4",
    "4 1 1 0 2 1 1 2 10 3 1 1 1 1 3 1 1 3 1 1 1 0 1 2 1 1 0 0 1 0 1 1 1 2 0 1 1 2 4 3 3 4 3 2 0 2",
    "2 1 0 1 1 2 1 1 1 1 1 1 0 1 1 0 1 1 0 0 0 0 0 0 1 1 0 1 1 0 0 1 1 0 0 0 1 0 0 0 0 1 1 0 0 1",
    "0 1 1 0 1 0 0 1 1 1 16 10 3 9 7 6 3 4 6 1 1 6 6 3 3 10 2 3 1 1 1 2 1 3 4 1 2 2 1 1 1 1 1 1 0",
    "6 4 4 2 8 2 1 2 0 1 2 0 2 4 2 2 4 2 2 0 3 1 1 1 1 0 1 1 1 0 1 2 2 1 1 1 0 3 0 1 2 1 0 3 2 1",
    "1 0 1 0 1 0 0 0 0 1 0 0 1 0 1 0 0 0 0 0 6 3 3 3 7 2 1 1 1 0 2 1 1 3 2 2 3 2 1 0 1 2 1 0 0 1",
    "1 1 0 1 5 4 3 1 1 1 1 1 1 1 1 1 0 1 1 0 1 1 0 0 1 0 1 0 1 1 1 1 1 0 1 0 0 0 1 0 0 1 0 1 0 1",
    "1 0 1 2 1 1 0 2 0 0 2 0 1 0 0 1 0 0 0 0 1 0 0 0 3 1 0 2 0 1 2 2 1 0 1 1 0 0 1 0 4 1 1 1 0 0",
    "1 0 1 1 1 0 0 0 1 0 1 1 0 1 0 0 0 0 0 0 1 0 0 1 0 0 0 0 1 0 1 0 1 0 0 1 0 0 0 0 0 1 0 0 1 0",
    "0 0 1 0 0 1 0 0 0 0 0 0 5 3 2 3 6 2 0 0 1 1 2 1 1 2 2 2 2 2 1 0 1 1 0 0 1 1 2 0 1 1 4 3 3 1",
    "1 0 1 1 1 1 1 1 0 0 1 0 0 1 0 0 0 0 0 1 1 0 1 1 0 0 0 0 1 0 0 1 0 1 1 0 1 1 0 1 8 2 1 1 1 1",
    "2 1 1 2 1 1 1 0 1 1 1 1 0 0 0 0 1 0 1 1 0 1 0 2 1 1 0 1 1 1 0 0 0 0 1 0 0 0 1 0 0 0 0 1 0 0",
    "0 1 0 1 0 1 0 0 0 1 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0 0 1 0 1 0 0 1 1 0 0 1 0 1 0 0 0 0 0",
    "0 1 1 0 1 1"]
  pairs 0 0 [
    "1"]
  pairs 0 4 [
    "1"]
  pairs 4 0 [
    "1"]
  pairs 2 5 [
    "1 1 1 0 1 0 1 0 0 1 0 0 0 1 0 1 0 1 0 0 1 0 1 0 0 0 0 1 0 0 1 0 1 0 1 0 0 0 1 0 1 1 0 0 1 1",
    "1 1 1 1 1 1 1 1 0 1 1 0 1 0 0 0 1 0 1 1 0 1 1 1 1 0 1 0 0 0 1 0 1 1 1 1 1 0 0 1 1 1 1 1 1 1",
    "0 1 1 1 1 1 1 1 1 1 1 0 1 0 0 1 0 0 1 1 1 1 1 1 1 1 0 0 1 0 1 1 1 1 1 1 0 1 1 0 1 0 1 1 0 1",
    "1 1 1 1 1 1 1 1 0 0 1 0 1 1 0 1 1 1 1 1 1 0 1 0 1 1 0 0 1 0 0 1 1 0 1 1 0 1 1 1 1 1 1 0 0 1",
    "0 1 0 1 1 0 0 0 0 0 1 0 0 1 0 0 1 0 1 0 1 1 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 0 1 0 1 0 0 0 0 0",
    "0 1 0 0 1 0 1 0 1 0 0 0 0 0 1 0 1 1 0 0 0 1 1 0 1 0 1 0 1 1 0 1 1 1 1 0 1 0 0 0 0 0 1 0 1 1",
    "1 1 1 0 0 0 1 1 1 1 0 1 1 0 1 0 0 1 1 1 1 1 1 1 1 0 0 0 1 0 1 1 1 1 1 0 1 0 1 1 0 0 1 0 1 1",
    "0 1 1 1 1 1 0 1 0 1 0 1 1 0 0 1 0 0 1 0 1 0 1 1 0 0 0 0 0 0 0 1 0 0 1 0 1 0 1 0 0 0 0 0 0 1",
    "0 1 1 0 0 0 0 1 1 0 1 0 0 1 0 1 1 1 1 1 0 0 0 0 1 1 1 1 0 1 1 0 1 0 1 1 1 1 1 0 1 0 1 1 0 1",
    "0 1 0 1 1 0 0 0 0 1 0 1 1 0 0 0 0 1 1 0 1 0 1 1 1 1 0 1 1 1 0 1 1 0 0 1 1 0 1 1 1 1"]
  pairs 3 3 [
    "1 1 1 0 1 0 0 0 1 0 1 0 1 0 0 0 1 0 1 0 0 1 0 0 0 0 1 0 0 1 0 1 0 0 0 1 0 1 0 1 0 0 0 1 0 1",
    "1 1 1 1 1 1 1 0 1 0 0 0 1 1 1 1 1 1 1 0 1 0 1 1 1 0 1 0 0 0 1 0 1 1 0 1 0 0 1 1 1 1 1 0 1 1",
    "1 1 0 1 1 0 1 1 0 1 0 0 1 0 1 1 1 1 1 1 0 0 1 1 1 1 1 0 1 0 0 1 0 1 0 0 1 1 1 0 0 1 0 0 1 0",
    "0 1 0 0 1 0 0 0 1 0 0 1 0 1 0 0 1 1 1 0 0 0 0 0 0 0 0 0 0 1 0 1 1 1 0 1 0 1 0 0 1 1 1 1 1 0",
    "1 0 1 1 0 1 0 0 0 0 1 0 1 1 0 1 1 1 1 0 1 1 0 1 0 1 1 1 1 1 1 0 1 0 1 1 1 1 2 1 1 1 1 1 1 0",
    "0 1 0 1 1 1 1 1 0 1 0 0 1 1 0 1 1 0 1 0 0 1 0 1 1 1 1 1 0 0 0 0 0 0 1 0 1 0 1 0 1 1 0 1 1 1",
    "0 1 1 1 0 0 1 0 1 1 0 1 0 0 1 1 0 1 1 1 1 0 1 1 0 0 0 1 0 0 1 0 1 1 0 0 0 0 0 1 0 0 1 0 1 0",
    "0 0 0 0 0 1 0 1 0 0 0 1 0 0 0 0 0 1 0 1 0 1 0 1 0 0 1 0 1 1 0 1 0 0 0 0 1 1 1 1 0 1 0 0 1 1",
    "0 1 0 1 0 0 1 0 1 0 0 0 1 1 0 1 0 0 0 0 1 0 1 1 0 1 0 1 1 1 0 0 1 1 0 1 0 1 1 1 0 1 1 0 1 0",
    "1 1 0 0 0 1 0 1 0 0 1 0 1 0 1 1 0 1 1 1 1"]
  pairs 3 4 [
    "1 1 1 0 1 0 0 1 0 0 0 0 1 0 1 0 0 1 0 0 1 0 0 0 0 0 1 0 0 1 0 0 1 0 0 0 0 0 1 0 0 0 1 0 0 0",
    "1 0 0 0 0 0 1 0 0 0 1 0 0 1 0 0 0 1 0 0 0 0 0 1 0 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 1 0 0 0 0",
    "0 0 1 0 0 0 1 0 0 1 0 0 0 0 1 0 1 0 1 0 0 0 1 0 1 1 1 1 1 1 1 1 0 1 1 0 0 1 0 0 0 0 1 1 0 1",
    "1 1 1 1 1 0 1 0 1 0 0 0 1 0 1 1 1 0 1 0 1 1 0 0 1 0 1 0 1 1 0 0 1 0 0 0 0 0 1 0 0 1 1 0 0 1",
    "1 0 0 1 0 0 0 0 0 1 1 0 1 1 1 0 1 1 0 0 1 0 1 1 1 0 1 0 0 0 0 1 0 0 1 1 0 1 0 0 1 1 1 1 1 0",
    "1 1 1 1 0 1 1 0 1 1 1 0 1 1 0 0 1 0 0 0 0 0 1 0 1 1 1 1 1 1 1 1 1 0 1 1 0 0 1 0 0 1 1 1 1 1",
    "1 1 1 1 0 0 1 0 1 1 1 0 1 0 0 0 1 0 0 0 1 1 0 0 1 1 0 0 1 0 0 0 1 0 1 0 1 1 1 1 1 0 0 1 1 1",
    "1 1 0 0 1 0 0 1 0 1 0 0 1 1 1 0 0 1 0 0 1 1 0 0 1 1 0 0 1 1 0 0 0 1 0 0 0 1 0 1 0 1 0 1 1 0",
    "1 1 1 0 1 1 0 0 0 1 0 1 0 1 1 1 1 1 0 0 1 1 1 1 1 0 0 1 0 0 0 1 0 0 0 1 0 0 1 0 0 0 0 1 0 0",
    "1 0 1 0 0 1 1 1 0 0 0 0 0 0 0 0 0 1 0 0 0 1 0 0 0 1 0 0 0 0 1 0 0 0 1 0 0 0 0 0 1 0 0 0 1 0",
    "0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 1 0 0 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0",
    "0 0 1 0 1 1 0 1 0 1 1 0 1 0 0 0 1 0 0 0 0 1 1 0 1 1 1 1 0 1 1 0 0 1 0 0 0 1 0 1 0 1 1 1 0 0",
    "1 0 0 1 1 0 0 1 0 0 0 0 0 0 0 1 0 0 0 1 1 0 1 0 1 0 0 1 0 0 0 1 1 0 1 1 1 0 1 0 1 1 0 1 0 0",
    "0 0 0 1 0 1 1 0 1 1 1 1 0 1 1 0 1 0 0 1 1 1 1 1 1 1 1 0 1 1 0 0 1 0 0 0 1 1 1 1 1 1 2 1 1 2",
    "1 1 0 1 1 0 1 1 1 1 1 2 1 1 1 1 0 1 1 0 1 0 0 0 0 0 1 0 0 1 1 1 0 1 1 1 0 1 0 0 1 1 1 1 2 1",
    "1 1 1 1 1 0 0 1 0 1 1 1 1 1 0 0 1 0 0 1 1 1 0 1 1 1 1 0 1 1 1 0 0 1 0 0 1 0 1 1 0 1 2 1 1 1",
    "2 1 1 1 1 0 0 1 1 1 1 2 1 1 1 1 1 1 0 0 1 0 0 0 1 1 0 1 1 0 1 0 0 1 0 1 1 1 1 1 0 0 0 0 0 1",
    "0 0 0 1 0 1 0 0 1 1 0 0 1 1 0 0 1 0 0 0 1 0 0 0 1 1 0 1 1 0 1 0 0 1 0 1 1 1 1 1 0 0 0 0 0 0",
    "0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 1 0 1 1 0 0 1 1 0 1 0 1 0 0 1 0 0 1 0 1 0 1 1 1 1 0 1 1 1 0",
    "1 0 1 1 1 0 1 1 0 1 0 0 0 0 0 0 0 1 0 0 1 0 1 0 1 1 0 1 1 1 0 1 1 1 0 0 1 0 1 1 0 0 1 0 0 1",
    "1 0 1 0 1 1 1 1 0 1 1 1 0 1 0 1 1 1 0 1 2 1 1 1 2 1 1 1 1 1 0 1 1 1 0 0 0 1 0 0 1 1 0 1 1 1",
    "1 0 1 1 0 0 0 1 0 0 0 0 1 1 0 0 1 1 1 0 1 1 0 1 0 0 1 0 0 1 1 0 1 1 1 1 0 1 1 0 0 0 0 0 0 0",
    "0 0 0 0 0 1 0 0 0 1 0 1 0 0 1 0 1 0 1 1 0 1 1 1 0 0 1 1 0 1 1 1 0 0 0 0 0 1 0 0 1 0 1 1 0 0",
    "0 1 0 0 0 1 1 0 0 1 1 0 1 1 1 1 0 0 1 0 1 1 0 0 0 0 0 0 0 1 0 0 0 1 0 0 1 0 1 1 0 0 0 0 0 0",
    "0 0 0 1 0 0 0 1 0 0 1 0 0 0 1 0 0 0 0 0 0 0 0 0 1 0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 1 0 0 1 0 0",
    "0 0 0 1 0 0 0 0 0 0 0 0 0 1 0 0 0 1 0 0 1 0 0 0 0 0 0 0 1 0 1 0 0 0 1 0 0 0 0 0 1 0 1 0 1 0",
    "1 0 0 0 1 0 0 1 1 0 0 1 1 0 0 1 0 0 0 0 0 0 0 0 0 1 1 0 1 1 1 0 1 1 0 0 0 0 0 1 0 1 1 1 0 0",
    "0 1 0 0 0 0 0 0 1 0 0 1 1 0 1 0 0 0 0 1 1 1 1 0 1 0 0 1 1 0 1 0 0 1 0 0 0 1 1 0 0 1 1 0 0 1",
    "0 0 0 0 0 0 1 0 1 0 1 1 1 1 1 0 0 0 0 1 1 1 1 0 1 0 0 0 1 0 0 1 0 1 0 0 0 1 1 0 1 0 0 0 0 1",
    "0 0 0 1 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 1 0 1 0 0 0 1 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0",
    "0 1 1 0 1 0 1 0 0 1 0 0 0 0 0 0 1 1 0 1 1 1 0 1 0 0 0 1 1 0 1 0 0 0 0 0 0 0 1 0 1 1 0 1 0 1",
    "1 1 0 0 1 1 0 0 0 1 0 0 1 1 1 0 1 1 1 0 1 0 0 0 0 1 1 1 1 2 1 1 1 0 1 1 1 0 0 0 1 0 1 1 1 0",
    "1 1 0 0 1 0 0 0 1 1 0 1 1 0 1 0 0 0 1 0 1 1 1 0 1 1 0 0 0 0 0 0 0 1 0 0 1 0 1 0 1 1 0 1 0 1",
    "1 0 1 1 1 0 0 0 1 0 1 1 0 0 1 0 0 1 1 0 1 1 1 0 1 0 1 1 0 0 0 1 0 0 1 0 1 1 0 0 0 0 0 0 0 1",
    "0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 0 1 0 1 0 0 0 0 1 0 0 0 0 0 0 1 0 1 0 0 1 0 1 0 0 0 1 0 0 1 1",
    "0 1 0 0 0 0 0 1 1 1 1 0 0 1 0 0 1 1 0 1 0 0 1 0 0 1 0 1 0 0 0 0 1 1 0 1 0 0 0 0 0 1 0 1 1 0",
    "1 0 0 1 1 1 0 0 1 1 0 1 0 1 1 1 0 1 1 0 1 0 1 1 0 0 0 1 0 1 0 0 1 0 1 0 1 1 0 1 1 1 1"]
  term 3 4 [] [0,0,0] 1
  term 3 4 [] [1,0,0] 0
  term 3 4 [[2,1,0]] [2,1,0] 1
  term 3 4 [[2,1,0]] [3,0,0] 0
  term 3 5 [[2,1,0],[2,1,0],[2,1,0],[2,1,0]] [5,4,3] 32
  term 4 4 [[2,2,0,0],[2,2,0,0],[2,2,0,0]] [4,4,2,2] 6
  term 4 5 [[3,2,1,0],[3,2,1,0]] [5,4,2,1] 4
  term 4 5 [[3,2,1,0],[1,0,0,0],[3,2,1,0]] [5,4,3,1] 12
  term 4 5 [[3,2,1,0],[0,0,0,0],[3,2,1,0]] [5,5,1,1] 1
  term 5 4 [[2,1,1,0,0],[2,1,1,0,0],[2,1,1,0,0]] [4,3,2,2,1] 19
-- End generated fixture

run_cmd do
  match boundary *> fixture with
  | .error msg => throwError "Independent LR mismatch. {msg}"
  | .ok _ => Lean.logInfo "Matched all independent LR controls"

end LRIndependent
