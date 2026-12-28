module

public import ThreeGlobal.ExchangeSimplifyProbe

/-!
# Arbitrarily deep towers with asymmetric rectangle extensions

The proof follows execution of the partial algorithm, so no general
enumerative fallback is required. In particular each level can increase
the height by an odd number and contributes the expected binomial factor.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Compute Algorithm.Extension Wreath

inductive Stretched : ℕ → ℕ → Partitions → Levels → Prop
  | start : Stretched 0 0 [] []
  | extend {k m j w : ℕ} {l : Partitions} {xs : Levels}
      (b : Stretched k m l xs) (lo : 1 ≤ j) (hi : 1 ≤ w) :
      Stretched (k+(j+j)+1) (m+(w+w)) (stretch k m j w l) (xs ++ [(j+w,min j w)])

namespace Stretched

variable {k m : ℕ} {l : Partitions} {xs : Levels}

theorem clean (b : Stretched k m l xs) : l.map trim = l := by
  induction b with
  | start => rfl
  | @extend _ m _ w _ _ _ _ hi ih =>
    simp only [stretch,List.map_cons,trim_replicate hi,trim_replicate (show 0 < m+w by omega),ih]

theorem length_le (b : Stretched k m l xs) : xs.length ≤ k := by
  induction b with
  | start => exact le_rfl
  | extend _ _ _ ih =>
    rw [List.length_append,List.length_singleton]
    omega

theorem computes (b : Stretched k m l xs) (fuel : ℕ) (enough : xs.length < fuel) :
    probe fuel k m l = some (.positive (towerDegree xs) xs) := by
  induction b generalizing fuel with
  | start =>
    cases fuel with
    | zero => omega
    | succ f =>
      change probe (f+1) 0 0 [] = some (.positive 1 [])
      rw [probe]
      rfl
  | extend b lo hi ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [List.length_append,List.length_singleton] at enough
      have e := probe_stretch b.clean (ih f (by omega)) lo hi
      simpa only [towerDegree,List.map_append,List.map_cons,List.map_nil,
        List.prod_append,List.prod_cons,List.prod_nil,mul_one] using e

theorem classify (b : Stretched k m l xs) :
    Compute.classify k m l = .positive (towerDegree xs) xs :=
  probe_sound (b.computes _ (Nat.lt_succ_self _))

def grow (problem : ℕ × ℕ × Partitions) (a : ℕ × ℕ) : ℕ × ℕ × Partitions :=
  let (k,m,l) := problem
  let (N,j) := a
  let w := N-j
  (k+(j+j)+1,m+(w+w),stretch k m j w l)

def encode (xs : Levels) : ℕ × ℕ × Partitions := xs.foldl grow (0,0,[])

theorem encoded (xs : Levels) (valid : ∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1) :
    Stretched (encode xs).1 (encode xs).2.1 (encode xs).2.2 xs := by
  induction xs using List.reverseRecOn with
  | nil => exact .start
  | append_singleton ys a ih =>
    obtain ⟨N,j⟩ := a
    have h := ih (fun z hz => valid z (List.mem_append_left _ hz))
    have ⟨lo,hi⟩ : 1 ≤ j ∧ 2*j ≤ N := valid (N,j) (by simp)
    have b := h.extend (w := N-j) lo (by omega)
    rw [min_eq_left (by omega : j ≤ N-j),Nat.add_sub_of_le (by omega : j ≤ N)] at b
    rw [encode,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact b

theorem roundtrip (xs : Levels) (valid : ∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1) :
    probe (xs.length+1) (encode xs).1 (encode xs).2.1 (encode xs).2.2 =
      some (.positive (towerDegree xs) xs) :=
  (encoded xs valid).computes _ (Nat.lt_succ_self _)

end Stretched
end ThreePlane.Exchange.Simplify
