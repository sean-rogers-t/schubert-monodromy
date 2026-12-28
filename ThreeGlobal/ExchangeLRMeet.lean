module

public import ThreeGlobal.ExchangeLRMoments
public import ThreeGlobal.ExchangeLRHalf
public import ThreeGlobal.ExchangeLRSigned

/-! Meet in the middle without enumerating pairs of half-shifts. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

def request (w : ℕ) (e : Event) : Event :=
  (w-e.1, if e.1 ≤ w then e.2 else 0)

private theorem atom_eq (x q d : ℕ) :
    atom d x q = kernel (d+2) ((x : ℤ) - q) := by
  rw [atom,kernel,show ((x : ℤ) - q).toNat = x - q by omega]
  split_ifs <;> first | rfl | omega

private theorem negative (ps : List Group) (d : ℕ) (z : ℤ) (neg : z < 0) :
    diff (kernel (d+2)) (expand ps) z = 0 := by
  rw [← expansion]
  generalize events ps = t
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [weight_cons,kernel,ite_eq_left (by omega),ih,mul_zero,zero_add]

theorem requests (A : List Event) (B : List Group) (w d : ℕ) :
    weight (A.map (request w)) (fun x => weight (events B) (atom d x)) =
      weight A (fun q => diff (kernel (d+2)) (expand B) ((w : ℤ)-q)) := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    rw [List.map_cons,weight_cons,ih,weight_cons]
    congr 1
    simp only [request]
    split
    next h =>
      rw [← Int.ofNat_sub h,← expansion]
      simp only [funext (atom_eq (w-e.1) · d)]
    next h => rw [zero_mul,negative _ _ _ (by omega),mul_zero]

theorem diff_append (f : ℤ → ℤ) (a b : List ℕ) (x : ℤ) :
    diff (diff f b) a x = diff f (a++b) x := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih => rw [List.cons_append,diff,diff,ih,ih]

def atCenter (l : List ℕ) (w d : ℕ) : ℤ :=
  let t := halves (blocks l)
  evaluate d ((events t.1).map (request w)) (events t.2)

theorem atCenter_eq (l : List ℕ) (w d : ℕ) :
    atCenter l w d = diff (kernel (d+2)) l w := by
  rw [atCenter]
  dsimp only
  rw [evaluate_eq,requests,expansion,diff_append,diff_perm (restore l)]

/-- Exact fuel supplied to the sweep. Its units are insertions and queries. -/
theorem atCenter_fuel (l : List ℕ) (w d : ℕ) :
    atCenter l w d =
      let t := halves (blocks l)
      sweep d (traffic l)
        (ordered ((events t.1).map (request w))) (ordered (events t.2)) #[] 0 := by
  simp only [atCenter,evaluate,List.length_map,length_events,traffic]

def meet (l : List ℕ) : ℕ :=
  if l.length < 2 then direct l
  else if l.sum % 2 = 0 then (atCenter l (l.sum / 2) (l.length-2)).toNat else 0

theorem meet_eq (l : List ℕ) : meet l = count l := by
  rw [meet]
  split
  · exact direct_eq l
  next h =>
    have e : ¬ l.isEmpty = true := by rw [List.isEmpty_iff]; intro eq; subst l; simp at h
    rw [← direct_eq,direct,ite_eq_right e]
    simp only [atCenter_eq,show l.length - 2 + 2 = l.length by omega,value]

/-- Compare one streamed binomial row per event to one kernel
per grouped leaf and to the numeric scan width. -/
def splitCharge (l : List ℕ) := traffic l

def select (l : List ℕ) : ℕ :=
  if splitCharge l ≤ min (work l) l.sum then meet l else choose l

def adaptive (l : List ℕ) := select (l.filter (0 < ·))

theorem select_eq (l : List ℕ) : select l = count l := by
  simp [select,meet_eq,choose_eq]

theorem adaptive_eq (l : List ℕ) : adaptive l = count l := by
  rw [adaptive,select_eq,count_filter_pos]

end ThreePlane.Compute.LR.Signed.MITM
