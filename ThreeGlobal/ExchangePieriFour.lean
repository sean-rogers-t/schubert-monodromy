module

public import ThreeGlobal.ExchangePieriDegree

/-!
# Four distinguished labels in the strict two-plane problem

Choose four active labels, including those of weight w−1.
Take one unit from each. The residual weights sum to 2(w−2)
and are bounded by w−2. We reserve four coordinates for two
independent quotient maps and pack the other normal positions
into n−4 coordinates.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double

open ThreePlane.Frame
variable {ι : Type} [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}

structure Four (s : Shape a n m) where
  labels : Finset ι
  size : labels.card = 4
  pos : ∀ i ∈ labels, 0 < weight a i
  wide : 2 ≤ width m a
  mid : ∀ i ∉ labels, weight a i ≤ width m a - 2
  strict : ∀ i, weight a i < width m a

theorem choose_four (s : Shape a n m) (many : 4 ≤ (active a).card)
    (strict : ∀ i, weight a i < width m a) : Nonempty (Four s) := by
  classical
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (active a).card by omega)
  have w : 2 ≤ width m a := lt_of_le_of_lt (mem_active.mp hj) (strict j)
  let T := Finset.univ.filter fun i => weight a i = width m a - 1
  have cap : T.card ≤ 4 := by
    have e : ∑ i ∈ T, weight a i = T.card * (width m a - 1) :=
      Finset.sum_const_nat fun _ h => (Finset.mem_filter.mp h).2
    have u := Finset.sum_le_sum_of_subset (f := weight a) (Finset.subset_univ T)
    rw [e,(areas s).2] at u
    by_contra! bad
    have := Nat.mul_le_mul_right (width m a - 1) (show 5 ≤ T.card from bad)
    omega
  have sub : T ⊆ active a := by
    intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact mem_active.mpr (by omega)
  obtain ⟨U,u,v,e⟩ := Finset.exists_subsuperset_card_eq sub cap many
  refine ⟨U,e,fun i h => mem_active.mp (v h),w,fun i hi => ?_,strict⟩
  have no : weight a i ≠ width m a - 1 :=
    fun eq => hi (u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))
  have := strict i
  omega

namespace Four

variable {s : Shape a n m} (t : Four s)

open scoped Classical in
def take (i : ι) := if i ∈ t.labels then 1 else 0

def left (i : ι) := weight a i - t.take i

theorem left_add (i : ι) : t.left i + t.take i = weight a i := by
  apply Nat.sub_add_cancel
  unfold take
  split
  next h => exact t.pos _ h
  exact Nat.zero_le _

theorem left_bound (i : ι) : t.left i ≤ width m a - 2 := by
  unfold left take
  split
  · have := t.strict i
    omega
  next h => exact t.mid i h

theorem left_sum : ∑ i, t.left i = 2 * (width m a - 2) := by
  have c : ∑ i, t.take i = 4 := by
    classical
    simp [take, t.size]
  have ar : (∑ i, t.left i) + ∑ i, t.take i = 2 * width m a := by
    rw [← Finset.sum_add_distrib,← (areas s).2]
    exact Finset.sum_congr rfl (fun i _ => t.left_add i)
  omega

include t in
theorem big : 4 ≤ n := by
  have := t.wide
  have := s.size
  have := (areas s).1
  omega

def rect (x : ι × Fin n) := x.2.val < a x.1 1

def short (x : ι × Fin n) :=
  a x.1 1 + t.take x.1 < x.2.val ∧ x.2.val ≤ a x.1 0

def normal (x : ι × Fin n) := rect (a := a) x ∨ t.short x

def start (f : ι → ℕ) (i : ι) :=
  ∑ j ∈ Finset.univ.filter (fun j => Fintype.equivFin ι j < Fintype.equivFin ι i), f j

private theorem end_le (f : ι → ℕ) (i : ι) : start f i + f i ≤ ∑ j, f j := by
  classical
  let B := Finset.univ.filter (fun j => Fintype.equivFin ι j < Fintype.equivFin ι i)
  have h := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ (insert i B))
  rwa [Finset.sum_insert (by simp [B]),add_comm] at h

private theorem order (f : ι → ℕ) {i j : ι}
    (h : Fintype.equivFin ι i < Fintype.equivFin ι j) : start f i + f i ≤ start f j := by
  classical
  let B := fun u => Finset.univ.filter (fun v => Fintype.equivFin ι v < Fintype.equivFin ι u)
  have hsub : insert i (B i) ⊆ B j := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hu with rfl|hv
    · exact h
    exact lt_trans (Finset.mem_filter.mp hv).2 h
  have e := Finset.sum_le_sum_of_subset (f := f) hsub
  rwa [Finset.sum_insert (by simp [B]),add_comm] at e

private theorem label (f : ι → ℕ) {i j : ι} {x y : ℕ}
    (hx : x < f i) (hy : y < f j)
    (e : start f i + x = start f j + y) : i = j := by
  rcases lt_trichotomy (Fintype.equivFin ι i) (Fintype.equivFin ι j) with h|h|h
  · have := order f h
    omega
  · exact (Fintype.equivFin ι).injective h
  have := order f h
  omega

def ticket (x : ι × Fin n) :=
  start t.left x.1 + (x.2.val - (a x.1 1 + t.take x.1 + 1))

open scoped Classical in
def addr (x : ι × Fin n) :=
  if rect (a := a) x then
    4 + (width m a - 2) + (start (fun i => a i 1) x.1 + x.2.val)
  else 4 + if t.ticket x < width m a - 2 then t.ticket x else t.ticket x - (width m a - 2)

private theorem short_bound {x : ι × Fin n} (hx : t.short x) :
    x.2.val - (a x.1 1 + t.take x.1 + 1) < t.left x.1 := by
  have := t.left_add x.1
  have := weight_add s x.1
  unfold short at hx
  omega

private theorem ticket_lt {x : ι × Fin n} (hx : t.short x) :
    t.ticket x < 2 * (width m a - 2) := by
  unfold ticket
  exact (Nat.add_lt_add_left (t.short_bound hx) _).trans_le
    ((end_le t.left x.1).trans_eq t.left_sum)

private theorem rect_addr {x : ι × Fin n} (hx : rect (a := a) x) :
    t.addr x = 4 + (width m a - 2) + (start (fun i => a i 1) x.1 + x.2.val) ∧
    t.addr x < n := by
  have e : start (fun i => a i 1) x.1 + x.2.val < ∑ i, a i 1 :=
    (Nat.add_lt_add_left hx _).trans_le (end_le _ x.1)
  have := t.wide
  have := s.size
  have := (areas s).1
  rw [addr,ite_eq_left hx]
  exact ⟨rfl,by omega⟩

private theorem short_addr {x : ι × Fin n} (hx : t.short x) :
    4 ≤ t.addr x ∧ t.addr x < 4 + (width m a - 2) ∧
    (t.ticket x = t.addr x - 4 ∨ t.ticket x = t.addr x - 4 + (width m a - 2)) := by
  have ne : ¬rect (a := a) x := by unfold rect; unfold short at hx; omega
  have := t.ticket_lt hx
  rw [addr,ite_eq_right ne]
  split <;> omega

def lane (x : ι × Fin n) : Fin n :=
  if h : t.addr x < n then ⟨t.addr x,h⟩ else x.2

theorem lane_rect {x : ι × Fin n} (hx : rect (a := a) x) :
    (t.lane x).val = 4 + (width m a - 2) + (start (fun i => a i 1) x.1 + x.2.val) := by
  rw [lane,dite_eq_left (t.rect_addr hx).2]
  exact (t.rect_addr hx).1

private theorem lane_short {x : ι × Fin n} (hx : t.short x) :
    4 ≤ (t.lane x).val ∧ (t.lane x).val < 4 + (width m a - 2) ∧
    (t.ticket x = (t.lane x).val - 4 ∨
      t.ticket x = (t.lane x).val - 4 + (width m a - 2)) := by
  have := t.short_addr hx
  have := (areas s).1
  have := s.size
  have := t.wide
  rw [lane,dite_eq_left (by omega : t.addr x < n)]
  exact t.short_addr hx

theorem lane_ge {x : ι × Fin n} (h : t.normal x) : 4 ≤ (t.lane x).val := by
  rcases h with hx | hx
  · rw [t.lane_rect hx]
    omega
  exact (t.lane_short hx).1

theorem alone {x y : ι × Fin n} (hx : rect (a := a) x) (hy : t.normal y)
    (e : t.lane x = t.lane y) : x = y := by
  have k := congrArg Fin.val e
  rw [t.lane_rect hx] at k
  rcases hy with h | h
  · rw [t.lane_rect h] at k
    have eq := Nat.add_left_cancel k
    have i := label (fun l => a l 1) hx h eq
    rw [i] at eq
    exact Prod.ext i (Fin.ext (Nat.add_left_cancel eq))
  have := (t.lane_short h).2.1
  omega

private theorem identical {x y : ι × Fin n} (hx : t.short x) (hy : t.short y)
    (e : t.ticket x = t.ticket y) : x = y := by
  have l := label t.left (t.short_bound hx) (t.short_bound hy) e
  apply Prod.ext l
  apply Fin.ext
  unfold ticket at e
  unfold short at hx hy
  rw [l] at e hx
  omega

theorem differ {x y : ι × Fin n} (hx : t.short x) (hy : t.short y)
    (e : t.lane x = t.lane y) (h : x.1 = y.1) : x = y := by
  have ex := (t.lane_short hx).2.2
  have ey := (t.lane_short hy).2.2
  rw [e] at ex
  apply t.identical hx hy
  have b := t.left_bound y.1
  have bx := t.short_bound hx
  have by' := t.short_bound hy
  have xlo : start t.left x.1 ≤ t.ticket x := Nat.le_add_right ..
  have ylo : start t.left y.1 ≤ t.ticket y := Nat.le_add_right ..
  have xhi : t.ticket x < start t.left x.1 + t.left x.1 := Nat.add_lt_add_left bx _
  have yhi : t.ticket y < start t.left y.1 + t.left y.1 := Nat.add_lt_add_left by' _
  rw [h] at xlo xhi
  omega

theorem at_most_two {x y z : ι × Fin n} (hx : t.short x) (hy : t.short y)
    (hz : t.short z) (e : t.lane x = t.lane y) (d : t.lane x = t.lane z) :
    x = y ∨ x = z ∨ y = z := by
  have ex := (t.lane_short hx).2.2
  have ey := (t.lane_short hy).2.2
  have ez := (t.lane_short hz).2.2
  rw [← e] at ey
  rw [← d] at ez
  have h : t.ticket x = t.ticket y ∨ t.ticket x = t.ticket z ∨ t.ticket y = t.ticket z :=
    by omega
  exact h.imp (t.identical hx hy) (Or.imp (t.identical hx hz) (t.identical hy hz))

end Four
end ThreePlane.Compute.Pieri.Double
