module

public import ThreeGlobal.ExchangeRecoverClassify
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Towers of prime-power degree

For 2 ≤ j ≤ N/2, the binomial coefficient is strictly greater than N.
Kummer's bound puts every prime power dividing that coefficient at
most N. Thus a tower of degree p^e has only singleton-subset levels.
Their ordered exponents are a composition of e into positive parts.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {p e n j : ℕ} {xs : List (ℕ × ℕ)}

private theorem choose_above (lo : 2 ≤ j) (hi : 2*j ≤ n) : n < n.choose j := by
  induction j, lo using Nat.le_induction with
  | base =>
    have := Nat.mul_le_mul_left n (show 3 ≤ n-1 by omega)
    rw [← Nat.two_mul_choose_two] at this
    omega
  | succ j _ ih =>
    exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- A normalized subset level of prime-power degree acts on singletons. -/
theorem prime_power_level (lo : 1 ≤ j) (hi : 2*j ≤ n) (hp : p.Prime)
    (h : n.choose j = p^e) : n = p^e ∧ j = 1 ∧ 1 ≤ e := by
  have bound := Nat.pow_factorization_choose_le (p := p) (k := j) (show 0 < n by omega)
  rw [h,Nat.factorization_pow_self hp] at bound
  have small : j = 1 := by
    by_contra ne
    exact (choose_above (by omega) hi).not_ge (h.trans_le bound)
  rw [small,Nat.choose_one_right] at h
  refine ⟨h,small,?_⟩
  by_contra! no
  rw [show e = 0 by omega,pow_zero] at h
  omega

theorem tower_prime_power (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1)
    (hp : p.Prime) (h : towerDegree xs = p^e) :
    ∃ ns : List ℕ, (∀ r ∈ ns, 1 ≤ r) ∧ ns.sum = e ∧
      xs = ns.map fun r => (p^r,1) := by
  induction xs generalizing e with
  | nil =>
    have z : 0 = e := Nat.pow_right_injective hp.two_le ((pow_zero p).trans h)
    exact ⟨[],by simp,z,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,j⟩ := x
    obtain ⟨⟨lo,hi⟩,tail⟩ := List.forall_mem_cons.mp valid
    change n.choose j * towerDegree xs = p^e at h
    have left : n.choose j ∣ p^e := ⟨_,h.symm⟩
    have right : towerDegree xs ∣ p^e := ⟨_,h.symm.trans (Nat.mul_comm _ _)⟩
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp left
    obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hp).mp right
    have sum : a+b = e := by
      apply Nat.pow_right_injective hp.two_le
      change p^(a+b) = p^e
      rw [pow_add,← ha,← hb,h]
    obtain ⟨rfl,rfl,pos⟩ := prime_power_level (n := n) (j := j) lo hi hp ha
    obtain ⟨ns,good,size,rfl⟩ := ih tail hb
    exact ⟨a::ns,List.forall_mem_cons.mpr ⟨pos,good⟩,by rw [List.sum_cons,size,sum],rfl⟩

/-- Conversely every ordered composition gives a valid tower list of that degree. -/
theorem tower_prime_power_iff (hp : p.Prime) :
    ((∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1) ∧ towerDegree xs = p^e) ↔
    ∃ ns : List ℕ, (∀ r ∈ ns, 1 ≤ r) ∧ ns.sum = e ∧
      xs = ns.map fun r => (p^r,1) := by
  refine ⟨fun h => tower_prime_power h.1 hp h.2,?_⟩
  rintro ⟨ns,good,rfl,rfl⟩
  constructor
  · rw [List.forall_mem_map]
    intro r hr
    have le := Nat.pow_le_pow_right hp.pos (good r hr)
    rw [pow_one] at le
    exact ⟨le_rfl,by simpa only [mul_one] using hp.two_le.trans le⟩
  clear good
  induction ns with
  | nil => exact (pow_zero p).symm
  | cons a ns ih =>
    rw [List.sum_cons,pow_add,← ih]
    change (p^a).choose 1 * towerDegree (ns.map fun r => (p^r,1)) = _
    rw [Nat.choose_one_right]

variable {ns : List ℕ}

private theorem parts_zero (good : ∀ r ∈ ns, 1 ≤ r) (h : ns.sum = 0) : ns = [] := by
  cases ns with
  | nil => rfl
  | cons a ns =>
    have := good a List.mem_cons_self
    rw [List.sum_cons] at h
    omega

private theorem parts_one (good : ∀ r ∈ ns, 1 ≤ r) (h : ns.sum = 1) : ns = [1] := by
  cases ns with
  | nil => contradiction
  | cons a ns =>
    obtain ⟨lo,tail⟩ := List.forall_mem_cons.mp good
    rw [List.sum_cons] at h
    rw [parts_zero tail (by omega),show a = 1 by omega]

theorem tower_degree_one (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1)
    (h : towerDegree xs = 1) : xs = [] := by
  obtain ⟨ns,good,sum,rfl⟩ := tower_prime_power valid Nat.prime_two (h.trans (pow_zero 2).symm)
  rw [parts_zero good sum,List.map_nil]

theorem tower_prime (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1)
    (h : (towerDegree xs).Prime) : xs = [(towerDegree xs,1)] := by
  obtain ⟨ns,good,sum,eq⟩ := tower_prime_power valid h (pow_one _).symm
  rw [parts_one good sum,List.map_cons,List.map_nil,pow_one] at eq
  exact eq

theorem tower_prime_square (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1)
    (hp : p.Prime) (h : towerDegree xs = p*p) :
    xs = [(p*p,1)] ∨ xs = [(p,1),(p,1)] := by
  obtain ⟨ns,good,sum,rfl⟩ := tower_prime_power valid hp (h.trans (pow_two p).symm)
  cases ns with
  | nil => contradiction
  | cons a ns =>
    obtain ⟨lo,tail⟩ := List.forall_mem_cons.mp good
    rw [List.sum_cons] at sum
    rcases show a = 1 ∨ a = 2 by omega with rfl|rfl
    · right
      simp [parts_one tail (show ns.sum = 1 by omega)]
    left
    simp [parts_zero tail (show ns.sum = 0 by omega),pow_two]

end ThreePlane.Exchange.Wreath.Local
