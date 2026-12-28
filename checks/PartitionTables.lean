import ThreeGlobal.ExchangeWindowRead
import Mathlib.Data.List.Sublists

/- Finite controls for bounded recovery. Each parent has an independent
copy of the alphabet. Encode a point by all the letters on its path. -/
namespace PartitionTables

open ThreePlane.Exchange.Wreath.Local

abbrev Levels := List (ℕ × ℕ)
abbrev Table := Array (Array ℕ)

def points : Levels → List (List ℕ)
  | [] => [[]]
  | (n,j)::tail =>
    let ps := points tail
    let blocks := (List.range n).sublistsLen j
    ps.zipIdx.flatMap fun (p,i) => blocks.map fun b =>
      b.map (· + n*i) ++ p.map (· + n*ps.length)

def table (xs : Levels) : Table :=
  let ps := (points xs).toArray
  ps.map fun x => ps.map fun y =>
    let k := (x.filter fun u => !y.contains u).length
    3*k + k%2

-- The reader only sees the finite distance table, with gaps 0, 4, 6, 10, ...
def labels (d : Table) :=
  ((d.toList.flatMap Array.toList).eraseDups.filter (· != 0)).mergeSort

def cut (d : Table) (b : ℕ) : Bool :=
  let vs := List.range d.size
  vs.all fun x => vs.all fun y => vs.all fun z =>
    decide ((d[x]!)[y]! < b → (d[y]!)[z]! < b → (d[x]!)[z]! < b)

def extend (d : Table) (h : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | t+1, vs => vs.any fun x => extend d h t (vs.filter fun y => (d[x]!)[y]! == h)

def test (d : Table) (h r t : ℕ) : Bool :=
  let vs := List.range d.size
  vs.any fun x => vs.any fun y => (d[x]!)[y]! == r &&
    extend d h t (vs.filter fun z => (d[x]!)[z]! == h && (d[y]!)[z]! == h)

def run (d : Table) (L : ℕ) :=
  recover (cut d) (fun h r t =>
    if t+2 ≤ L then test d h r t else panic! "tuple exceeds cap") L (labels d)

def agrees (xs : Levels) : Bool :=
  let d := table xs
  [3,4,5].all fun L => run d L == xs.map fun (n,j) => (min n (L*j),j)

#guard (table []).size == 1
#guard labels (table [(4,2),(2,1)]) == [4,6,10]
#guard [4,6,10].map (cut (table [(4,2),(2,1)])) == [true,false,true]
#guard [[],[(4,2)],[(6,3)],[(8,3)],[(7,2)],[(2,1),(7,2)],[(7,2),(2,1)],
  [(2,1),(2,1),(2,1)]].all agrees

-- Include repeated points. Shorter matrices are restrictions of these.
def tuples (vs : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => let rest := tuples vs k; vs.flatMap fun x => rest.map (x :: ·)

def support (d : Table) (L : ℕ) :=
  ((tuples (List.range d.size) L).map fun p =>
    p.flatMap fun x => p.map fun y => (d[x]!)[y]!).eraseDups

-- All L-point observations coincide. One specified (L+1)-point pattern separates.
def sharp (a b : Levels) (L h r : ℕ) : Bool :=
  let d := table a
  let e := table b
  let s := support d L
  let u := support e L
  s.all u.contains && u.all s.contains && run d L == run e L &&
    !test d h r (L-1) && test e h r (L-1) && run d (L+1) == a && run e (L+1) == b

#guard sharp [(6,2),(2,1)] [(7,2),(2,1)] 3 6 4
#guard sharp [(2,1),(6,2)] [(2,1),(7,2)] 3 10 6
#guard [3,4,5].all fun L => sharp [(L,1)] [(L+1,1)] L 4 4

end PartitionTables
