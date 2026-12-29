module

public import ThreeGlobal.ExchangeComplexityStripTable
public import ThreeGlobal.ExchangeComplexityStripGradeCost

/-!
# Four competing strip plans

At each step the earlier direct scan and dense zeta table compete with
both a sparse disjoint-box table and a family of tables omitting one
coordinate apiece. The reservations cover the respective updates and
query sums, excluding key construction, hashing, memory and bit costs.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Dyadic

open Create (sign choices Short branchFactor)
open Hybrid (width)

variable {k m : ℕ}

def work (k m s t : ℕ) := s * depth m ^ k + t * (2 * depth m) ^ k

theorem mass_bound {α : Type} (xs : List α) (f : α → ℕ) {u : ℕ} (h : ∀ x, f x ≤ u) :
    mass xs f ≤ xs.length * u := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h x)

theorem key_visits (xs zs : List (Part k m)) :
    mass xs (fun x => (ancestors x).length) + mass zs (fun z => (cells z).length) ≤
      work k m xs.length zs.length :=
  Nat.add_le_add (mass_bound xs _ ancestors_length) (mass_bound zs _ cells_length)

def cost (k m s t : ℕ) := min (Range.cost k m s t) (min (work k m s t) (Grade.work k m s t))

def cap (k m : ℕ) := cost k m (width k m) (width k m)

theorem cap_old (k m : ℕ) : cap k m ≤ Range.cap k m (width k m) :=
  min_le_left ..

theorem cap_sparse (k m : ℕ) : cap k m ≤ width k m * (1 + 2^k) * depth m ^ k := by
  refine (min_le_right ..).trans ((min_le_left ..).trans (le_of_eq ?_))
  rw [work,mul_pow]
  ring

theorem cap_grade (k m : ℕ) : cap k m ≤ Grade.work k m (width k m) (width k m) :=
  (min_le_right ..).trans (min_le_right ..)

theorem cap_ge (k m : ℕ) : width k m ≤ cap k m := by
  refine le_min (Range.cap_ge ..) (le_min ?_ (Grade.work_ge ..))
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (depth_pos m))).trans (Nat.le_add_right ..)

theorem cost_le {s t : ℕ} (hs : s ≤ width k m) (ht : t ≤ width k m) :
    cost k m s t ≤ cap k m :=
  min_le_min (Range.cost_le hs ht)
    (min_le_min (Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ ht))
      (Grade.work_mono hs ht))

@[noinline] def prepare (I : Index k m) (a t : ℕ) (f : Part k m → ℕ) :
    Range.Prepared k m :=
  let xs := bucket I.layers a
  let w := work k m xs.length t
  let g := Grade.work k m xs.length t
  if Range.cost k m xs.length t ≤ min w g then Range.prepare I a t f
  else if w ≤ g then
    let table := build xs f
    (query table,w)
  else
    let table := Grade.prepare xs f
    (Grade.query table a,g)

theorem prepare_eq (I : Index k m) (a t : ℕ) (f : Part k m → ℕ) :
    prepare I a t f =
      (liftRow (bucket I.layers a) f, cost k m (bucket I.layers a).length t) := by
  rw [prepare,cost]
  dsimp only
  split
  next h => rw [min_eq_left h, Range.prepare_eq]
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    split
    next hw =>
      rw [min_eq_left hw]
      exact Prod.ext (funext (query_eq _ _)) rfl
    next hw =>
      rw [min_eq_right (le_of_not_ge hw)]
      exact Prod.ext (Grade.query_eq I a f) rfl

def charge (I : Index k m) (b : ℕ) : ℕ → Part k m → ℕ
  | 0, _ => 0
  | n+1, y =>
    let out := (bucket I.layers (b + size y)).length
    if Row y then cost k m (bucket I.layers b).length out
    else ∑ v ∈ choices y, (charge I b n v +
      (out + cost k m (bucket I.layers (b + size v)).length out))

@[noinline] def children (I : Index k m) (b out : ℕ) (y : Part k m)
    (child : Part k m → Vector × ℕ) : Multiset (Part k m × Range.Prepared k m) :=
  (choices y).val.map fun v =>
    let r := child v
    let p := prepare I (b + size v) out (atPart r.1)
    (v,p.1,r.2 + (out + p.2))

def paired (I : Index k m) (base : State) : ℕ → Part k m → Vector × ℕ
  | 0, _ => (base.data,0)
  | n+1, y =>
    let zs := bucket I.layers (base.degree + size y)
    if Row y then
      let p := prepare I base.degree zs.length (atPart base.data)
      (memo zs p.1,p.2)
    else
      let c := children I base.degree zs.length y (paired I base n)
      (memo zs (Range.combine y c),(c.map fun p => p.2.2).sum)

theorem paired_eq (I : Index k m) (base : State) (n : ℕ) (y : Part k m) :
    paired I base n y = (Create.create I base n y, charge I base.degree n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [paired,Create.create,charge]
    dsimp only
    split
    · rw [prepare_eq]
    rw [funext ih,children,Create.children]
    simp only [prepare_eq,Multiset.map_map]
    refine Prod.ext ?_ rfl
    dsimp only
    apply congrArg (memo _)
    funext z
    rw [Range.combine,Create.combine,Multiset.map_map,Multiset.map_map]
    rfl

theorem charge_old (I : Index k m) (b n : ℕ) (y : Part k m) :
    charge I b n y ≤ Range.charge I b n y := by
  induction n generalizing y with
  | zero => exact le_rfl
  | succ n ih =>
    rw [charge,Range.charge]
    dsimp only
    split
    · exact min_le_left ..
    refine Finset.sum_le_sum fun v _ => ?_
    exact Nat.add_le_add (ih _) (Nat.add_le_add_left (min_le_left ..) _)

theorem charge_le (I : Index k m) (b n : ℕ) (y : Part k m) {h : ℕ} (sh : Short h y) :
    charge I b n y ≤ branchFactor h * cap k m := by
  have layer (a : ℕ) : (bucket I.layers a).length ≤ width k m := by
    rw [I.layers_eq,I.items_eq]
    exact Hybrid.layer_bound ..
  induction n generalizing h y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [charge]
    dsimp only
    split
    · exact (cost_le (layer _) (layer _)).trans
        (Nat.le_mul_of_pos_left _ (Create.branchFactor_pos h))
    next nr =>
      cases h with
      | zero => exact (nr (fun i _ => sh i (Nat.zero_le _))).elim
      | succ h =>
        have hp : h ≠ 0 := by
          rintro rfl
          exact nr (fun i hi => sh i hi)
        calc
          _ ≤ ∑ _v ∈ choices y, (branchFactor h + 2) * cap k m := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [Nat.add_mul,two_mul]
            exact Nat.add_le_add (ih v (Create.shorter sh ((Create.mem_choices ..).mp hv)))
              (Nat.add_le_add ((layer _).trans (cap_ge _ _))
                (cost_le (layer _) (layer _)))
          _ = (choices y).card * ((branchFactor h + 2) * cap k m) := by
            rw [Finset.sum_const,smul_eq_mul]
          _ ≤ 2^h * ((branchFactor h + 2) * cap k m) :=
            Nat.mul_le_mul_right _ (Create.card_choices_short sh)
          _ = _ := by conv_rhs => rw [Create.branchFactor,ite_eq_right hp,Nat.mul_assoc]

end ThreePlane.Compute.LR.Product.Dyadic
