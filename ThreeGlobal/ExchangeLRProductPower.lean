module

public import ThreeGlobal.ExchangeLRProductSearch
public import Mathlib.Data.Nat.Log

/-!
# Direct recognition of towers of prime-power degree

In degree `p^e` the normalized towers are compositions of the exponent.
At `e` off-diagonal centers the only possible composition consists of
ones. At intermediate rank there are at least two compositions.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

open ThreePlane.Exchange.Wreath

variable {p e r : ℕ} {xs : Levels}

private theorem length_bound (ns : List ℕ) (h : ∀ a ∈ ns, 1 ≤ a) :
    ns.length ≤ ns.sum := by
  induction ns with
  | nil => simp
  | cons x xs ix =>
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp h
    have := ix tail
    rw [List.length_cons,List.sum_cons]
    omega

private theorem ones (ns : List ℕ) (h : ∀ n ∈ ns, 1 ≤ n) (sum : ns.sum = ns.length) :
    ns = List.replicate ns.length 1 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨lo,h⟩ := List.forall_mem_cons.mp h
    have le := length_bound ns h
    rw [List.sum_cons,List.length_cons] at sum
    rw [List.length_cons,List.replicate_succ,show n = 1 by omega]
    exact congrArg (1 :: ·) (ih h (by omega))

theorem fits_power (prime : p.Prime) :
    Fits (p^e) r xs ↔
      ∃ ns : List ℕ, (∀ a ∈ ns, 1 ≤ a) ∧ ns.sum = e ∧ ns.length = r ∧
        xs = ns.map fun a => (p^a,1) := by
  have count (ns : List ℕ) :
      offDiagonal (ns.map fun a => (p^a,1)) = ns.length := by
    induction ns with
    | nil => rfl
    | cons a ns ih =>
      rw [List.map_cons,List.length_cons]
      change 1 + offDiagonal _ = _
      rw [ih,add_comm]
  constructor
  · rintro ⟨good,h,n⟩
    obtain ⟨ns,lo,sum,rfl⟩ := Local.tower_prime_power good prime h
    exact ⟨ns,lo,sum,(count ns).symm.trans n,rfl⟩
  rintro ⟨ns,lo,sum,n,rfl⟩
  have g := (Local.tower_prime_power_iff (xs := ns.map fun a => (p^a,1))
    (e := e) prime).mpr ⟨ns,lo,sum,rfl⟩
  exact ⟨g.1,g.2,(count ns).trans n⟩

theorem maximal_power (prime : p.Prime) :
    Fits (p^r) r xs ↔ xs = List.replicate r (p,1) := by
  rw [fits_power prime]
  constructor
  · rintro ⟨ns,h,e,n,rfl⟩
    rw [ones ns h (e.trans n.symm),n,List.map_replicate,pow_one]
  rintro rfl
  refine ⟨List.replicate r 1,?_,by simp,by simp,by simp⟩
  exact fun a h => le_of_eq (List.eq_of_mem_replicate h).symm

theorem search_power (prime : p.Prime) :
    search (p^r) r = .one (List.replicate r (p,1)) :=
  (search_one_iff (pow_pos prime.pos _)).mpr (fun _ => maximal_power prime)

theorem search_many {d : ℕ} (hd : 0 < d) :
    search d r = .many ↔ ∃ u v, Fits d r u ∧ Fits d r v ∧ u ≠ v := by
  have t := search_exact hd r
  constructor
  · rintro h
    rw [h] at t
    exact t
  rintro ⟨u,v,hu,hv,ne⟩
  cases h : search d r with
  | zero => rw [h] at t; exact (t u hu).elim
  | one w =>
    have f := (search_one_iff hd).mp h
    exact (ne (((f u).mp hu).trans ((f v).mp hv).symm)).elim
  | many => rfl

theorem search_middle (prime : p.Prime) (lo : 2 ≤ r) (hi : r < e) :
    search (p^e) r = .many := by
  let a := e-r+1
  let tail := List.replicate (r-2) 1
  let f := fun i => (p^i,1)
  have ha : 1 < a := by unfold a; omega
  have ht : ∀ n ∈ tail, 1 ≤ n := fun _ h => (List.eq_of_mem_replicate h).symm.le
  have sum : tail.sum = r-2 := by simp [tail]
  have len : tail.length = r-2 := List.length_replicate
  have ar : a + (r-2) + 1 = e := by unfold a; omega
  refine (search_many (pow_pos prime.pos _)).mpr
    ⟨(a :: 1 :: tail).map f,(1 :: a :: tail).map f,?_,?_,?_⟩
  · refine (fits_power prime).mpr ⟨_,List.forall_mem_cons.mpr
      ⟨ha.le,List.forall_mem_cons.mpr ⟨le_rfl,ht⟩⟩,?_,?_,rfl⟩
    · simp only [List.sum_cons,sum]; omega
    simp only [List.length_cons,len]; omega
  · refine (fits_power prime).mpr ⟨_,List.forall_mem_cons.mpr
      ⟨le_rfl,List.forall_mem_cons.mpr ⟨ha.le,ht⟩⟩,?_,?_,rfl⟩
    · simp only [List.sum_cons,sum]; omega
    simp only [List.length_cons,len]; omega
  intro eq
  have he : p^a = p^1 := congrArg Prod.fst (List.cons.inj eq).1
  exact ha.ne' (Nat.pow_right_injective prime.two_le he)

theorem search_above (prime : p.Prime) (hi : e < r) : search (p^e) r = .zero := by
  have no (xs : Levels) (h : Fits (p^e) r xs) : False := by
    obtain ⟨ns,g,sum,len,_⟩ := (fits_power prime).mp h
    have := length_bound ns g
    omega
  cases q : search (p^e) r with
  | zero => rfl
  | one xs => exact (no xs (((search_one_iff (pow_pos prime.pos _)).mp q xs).mpr rfl)).elim
  | many =>
    obtain ⟨x,_,h,_⟩ := (search_many (pow_pos prime.pos _)).mp q
    exact (no x h).elim

/-- Skip the divisor search entirely on prime powers. A perfect-power
test at the least prime factor suffices. -/
def infer (d r : ℕ) : Report :=
  if r ≤ 1 ∨ d ≤ 1 then search d r else
    let p := d.minFac
    let e := Nat.log p d
    if p^e = d then
      if e = r then .one (List.replicate r (p,1))
      else if r < e then .many else .zero
    else search d r

theorem infer_eq (d r : ℕ) : infer d r = search d r := by
  rw [infer]
  split
  · rfl
  next h =>
    let p := d.minFac
    let e := Nat.log p d
    have prime : p.Prime := Nat.minFac_prime (by omega)
    dsimp only
    split
    next he =>
      have eq : search d r = search (p^e) r := congrArg (search · r) he.symm
      rw [eq]
      split
      next ew => rw [show e = r from ew,search_power prime]
      split
      next lo => exact (search_middle prime (by omega) lo).symm
      next hi => exact (search_above prime (by unfold e p; omega)).symm
    rfl

end ThreePlane.Compute.LR.Certificate
