import checks.ForgetEmpty

/-!
# Bounded inverse search in a fixed rectangle

Enumerate the partitions in the rectangle, including zero rows.
Visit lists of labels depth first. Branches stop at the label bound
or when the total area exceeds that of the rectangle. Only sorted,
trimmed positive-area multisets are visited. Repetitions are essential.
-/

namespace RectangleSearch

open ThreePlane.Compute

def parts : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k+1, m => [] :: (List.range (m+1)).reverse.flatMap fun i =>
      (parts k i).map (i :: ·)

theorem mem_parts {u : List ℕ} {k m : ℕ}
    (h : u.length ≤ k) (w : ∀ i ∈ u, i ≤ m) (p : u.Pairwise (· ≥ ·)) :
    u ∈ parts k m := by
  induction k generalizing u m with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [parts,this]
  | succ k ih =>
    cases u with
    | nil => exact List.mem_cons_self
    | cons i u =>
      obtain ⟨lo,sorted⟩ := List.pairwise_cons.mp p
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨i,?_,List.mem_map.mpr ⟨u,ih (Nat.le_of_succ_le_succ h)
        lo sorted,rfl⟩⟩
      exact List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le (w i List.mem_cons_self)))

variable (k m : ℕ) (xs : List (ℕ × ℕ))

def accepts (l : List (List ℕ)) : Bool :=
  decide (byPartitions k m l = .positive ((xs.map fun p => p.1.choose p.2).prod) xs)

theorem accepts_iff (l : List (List ℕ)) :
    accepts k m xs l = true ↔ ∃ d, classify k m l = .positive d xs := by
  rw [accepts,decide_eq_true_eq,byPartitions_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨d,hd⟩
  exact (classify_parameters hd).1 ▸ hd

open ThreePlane.Exchange.Algorithm.Extension

private theorem trim_fixed (p : List ℕ) : trim (trim p) = trim p := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    by_cases h : x = 0 ∧ trim t = []
    · simp [trim,h.1,h.2]
    simp only [trim,h,ite_false,ih]

abbrev Canon (l : List (List ℕ)) : Prop :=
  l.Pairwise (· ≤ ·) ∧ ∀ p ∈ l, p.sum ≠ 0 ∧ trim p = p

/-- A shortest witness can be chosen in canonical order without zero padding. -/
theorem canonical {l : Partitions} {d : ℕ} (h : classify k m l = .positive d xs) :
    ∃ u : Partitions, u.length ≤ l.length ∧ Canon u ∧ classify k m u = .positive d xs := by
  classical
  let P := fun r => ∃ u : Partitions, u.length = r ∧ classify k m u = .positive d xs
  have ex : ∃ r, P r := ⟨_,l,rfl,h⟩
  obtain ⟨u,len,ans⟩ := Nat.find_spec ex
  let v := u.map trim
  have ve : v.length = Nat.find ex := by simp [v,len]
  have good : classify k m v = .positive d xs :=
    (trim_eq ((classify_positive ℚ ..).mp ans).1).trans ans
  have valid := ((classify_positive ℚ ..).mp good).1
  let cmp := fun a b : List ℕ => decide (a ≤ b)
  have perm := List.mergeSort_perm v cmp
  refine ⟨_,perm.length_eq.trans_le (ve.trans_le
    (Nat.find_min' ex (show P l.length from ⟨l,rfl,h⟩))),⟨?_,?_⟩,positive_perm perm.symm good⟩
  · have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      simp only [cmp,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have ho : ∀ a b, (cmp a b || cmp b a) = true := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact le_total
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort ht ho v
  intro p hp
  have mem := perm.mem_iff.mp hp
  constructor
  · intro z
    have pe := List.perm_cons_erase mem
    have short := (drop_empty (valid_perm pe valid) z).trans (positive_perm pe good)
    have low := Nat.find_min' ex (show P (v.erase p).length from ⟨_,rfl,short⟩)
    have eq := pe.length_eq
    rw [List.length_cons] at eq
    omega
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact trim_fixed t

def visit : ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, l => if accepts k m xs l then some l else none
  | b+1, l => if accepts k m xs l then some l else
      (parts k m).findSome? fun u =>
        let t := l ++ [u]
        if (t.map List.sum).sum ≤ k*m ∧ Canon t then visit b t else none

def search : Option (List (List ℕ)) := visit k m xs (k*m) []

private theorem visit_sound {b : ℕ} {l r : List (List ℕ)} (h : visit k m xs b l = some r) :
    r.length ≤ l.length + b ∧ accepts k m xs r = true := by
  induction b generalizing l with
  | zero =>
    rw [visit] at h
    split at h
    next hit => exact Option.some.inj h ▸ ⟨le_rfl,hit⟩
    contradiction
  | succ b ih =>
    rw [visit] at h
    split at h
    next hit =>
      have e := Option.some.inj h
      subst r
      exact ⟨Nat.le_add_right _ _,hit⟩
    obtain ⟨u,_,hu⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hu
    split at hu
    · obtain ⟨len,good⟩ := ih hu
      rw [List.length_append,List.length_singleton] at len
      exact ⟨by omega,good⟩
    contradiction

private theorem visit_complete {l t : List (List ℕ)} {b d : ℕ}
    (lt : t.length ≤ b) (ok : Canon (l ++ t)) (h : classify k m (l ++ t) = .positive d xs) :
    (visit k m xs b l).isSome = true := by
  induction t generalizing l b with
  | nil =>
    rw [List.append_nil] at h
    have hit := (accepts_iff k m xs l).mpr ⟨d,h⟩
    cases b <;> simp [visit,hit]
  | cons u t ih =>
    cases b with
    | zero => simp at lt
    | succ b =>
      have v := ((classify_positive ℚ ..).mp h).1
      obtain ⟨height,width,sorted⟩ := v.1 u (by simp)
      have bound : ((l ++ [u]).map List.sum).sum ≤ k*m := by
        have area := v.2
        simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
          List.map_nil,List.sum_nil] at area ⊢
        omega
      rw [visit]
      split
      · rfl
      refine List.findSome?_isSome_iff.mpr ⟨u,mem_parts height width sorted,?_⟩
      dsimp only
      have ok' : Canon ((l ++ [u]) ++ t) := by simpa using ok
      have sub := List.sublist_append_left (l ++ [u]) t
      have keep : Canon (l ++ [u]) := ⟨ok'.1.sublist sub,fun z hz => ok'.2 z (sub.subset hz)⟩
      rw [ite_eq_left (And.intro bound keep)]
      exact ih (Nat.le_of_succ_le_succ lt) ok' (by simpa using h)

theorem search_sound {k m : ℕ} {xs : List (ℕ × ℕ)} {l : List (List ℕ)}
    (h : search k m xs = some l) :
    l.length ≤ k*m ∧ ∃ d, classify k m l = .positive d xs := by
  obtain ⟨len,hit⟩ := visit_sound k m xs (b := k*m) (l := []) h
  exact ⟨by simpa using len,(accepts_iff k m xs l).mp hit⟩

theorem search_iff :
    (search k m xs).isSome = true ↔
      ∃ (l : List (List ℕ)) (d : ℕ), l.length ≤ k*m ∧ classify k m l = .positive d xs := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨len,d,good⟩ := search_sound hl
    exact ⟨l,d,len,good⟩
  rintro ⟨l,d,len,good⟩
  obtain ⟨u,hu,ok,ans⟩ := canonical k m xs good
  exact visit_complete k m xs (l := []) (d := d) (hu.trans len) ok ans

theorem budget_iff (b : ℕ) :
    (visit k m xs b []).isSome = true ↔ ∃ (l : List (List ℕ)) (d : ℕ),
      l.length ≤ b ∧ classify k m l = .positive d xs := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨len,hit⟩ := visit_sound k m xs hl
    obtain ⟨d,good⟩ := (accepts_iff k m xs l).mp hit
    exact ⟨l,d,by simpa using len,good⟩
  rintro ⟨l,d,len,good⟩
  obtain ⟨u,hu,ok,ans⟩ := canonical k m xs good
  exact visit_complete k m xs (l := []) (d := d) (hu.trans len) ok ans

end RectangleSearch
