module

public import ThreeGlobal.ExchangeLRDP
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

/-!
# Distinct states and bounded scores

There is at most one retained witness for each triple of integer score
and two shapes. The score lies in the interval given by summing the
largest absolute ticket score on each processed arm, with zero for an
empty menu. Neither distinct arm labels nor correctness assumptions on
the two transition functions are needed for this estimate.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open Product

variable {ι : Type} {n k m s t : ℕ}

theorem compact_nodup {A B : Type} [DecidableEq B] [Hashable B]
    (key : A → B) (value : A → ℤ) (xs : List A) :
    ((compact key value xs).map key).Nodup := by
  have eq : ((compact key value xs).map key) = (table key value xs).keys := by
    rw [compact,List.map_map,← Std.HashMap.map_fst_toList_eq_keys]
    refine List.map_congr_left fun p hp => ?_
    rcases p with ⟨b,x⟩
    exact (found (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)).2
  rw [eq]
  exact Std.HashMap.nodup_keys

def maxScore : List (Ticket n k m s t) → ℕ
  | [] => 0
  | a :: as => max a.score.natAbs (maxScore as)

theorem maxScore_le {xs : List (Ticket n k m s t)} {b : ℕ} :
    maxScore xs ≤ b ↔ ∀ a ∈ xs, a.score.natAbs ≤ b := by
  induction xs with
  | nil => simp [maxScore]
  | cons x xs ih => rw [maxScore,max_le_iff,ih,List.forall_mem_cons]

theorem score_le {xs : List (Ticket n k m s t)} {a : Ticket n k m s t}
    (h : a ∈ xs) : a.score.natAbs ≤ maxScore xs :=
  maxScore_le.mp le_rfl a h

def radius (menu : Menu ι n k m s t) (l : List ι) : ℕ :=
  (l.map (fun i => maxScore (menu i))).sum

theorem radius_mono (menu : Menu ι n k m s t) {p l : List ι} (sub : p.Sublist l) :
    radius menu p ≤ radius menu l := by
  induction sub with
  | slnil => exact le_rfl
  | cons i _ ih => exact ih.trans (Nat.le_add_left ..)
  | cons_cons i _ ih => exact Nat.add_le_add le_rfl ih

theorem radius_le (menu : Menu ι n k m s t) (l : List ι) {b : ℕ}
    (h : ∀ i ∈ l, ∀ a ∈ menu i, a.score.natAbs ≤ b) :
    radius menu l ≤ l.length * b := by
  induction l with
  | nil => simp [radius]
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.succ_mul, Nat.add_comm _ b]
    exact Nat.add_le_add (maxScore_le.mpr u) (ih v)

variable [DecidableEq ι] {f : Trans k m} {g : Trans s t}
    {menu : Menu ι n k m s t} {l : List ι}

theorem compute_nodup (f : Trans k m) (g : Trans s t)
    (menu : Menu ι n k m s t) (l : List ι) :
    ((compute f g menu l).map State.code).Nodup := by
  cases l with
  | nil => simp [compute]
  | cons i l => exact compact_nodup _ _ _

theorem compute_score {S : State ι n k m s t} (h : S ∈ compute f g menu l) :
    S.score.natAbs ≤ radius menu l := by
  induction l generalizing S with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact le_rfl
  | cons i l ih =>
    change S ∈ extend f g menu i (compute f g menu l) at h
    obtain ⟨a,ha,q⟩ := List.mem_flatMap.mp (kept h)
    obtain ⟨p,hp,q⟩ := List.mem_flatMap.mp q
    obtain ⟨u,_,q⟩ := List.mem_flatMap.mp q
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp q
    exact (Int.natAbs_add_le a.score p.score).trans (Nat.add_le_add (score_le ha) (ih hp))

omit [DecidableEq ι] in
/-- An arbitrary set of allowed scores gives a direct product bound.
The finite sets of shapes here are used in the proof only. -/
theorem count_codes (scores : Finset ℤ) (xs : List (State ι n k m s t))
    (uniq : (xs.map State.code).Nodup) (allow : ∀ S ∈ xs, S.score ∈ scores) :
    xs.length ≤ scores.card * (k+m).choose k * (s+t).choose s := by
  let coords (S : State ι n k m s t) := (S.score,S.left,S.right)
  have nd : (xs.map coords).Nodup := by
    apply List.Nodup.of_map (f := fun p => (p.1,Product.key p.2.1,Product.key p.2.2))
    rw [List.map_map]
    exact uniq
  have sub : (xs.map coords).toFinset ⊆
      scores ×ˢ (Finset.univ : Finset (Part k m)) ×ˢ (Finset.univ : Finset (Part s t)) := by
    intro p hp
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact Finset.mem_product.mpr ⟨allow S hS,Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩
  have le := Finset.card_le_card sub
  simpa only [List.toFinset_card_of_nodup nd,List.length_map,Finset.card_product,
    Finset.card_univ, Product.card,Nat.mul_assoc] using le

/-- Number of retained witnesses after processing the given arms. -/
theorem compute_le (f : Trans k m) (g : Trans s t) (menu : Menu ι n k m s t) (l : List ι) :
    (compute f g menu l).length ≤
      (2 * radius menu l + 1) * (k+m).choose k * (s+t).choose s := by
  let b := radius menu l
  have count : (Finset.Icc (-(b : ℤ)) b).card = 2*b + 1 := by
    rw [Int.card_Icc]; omega
  rw [← count]
  refine count_codes _ _ (compute_nodup ..) fun S h => Finset.mem_Icc.mpr ?_
  have le : S.score.natAbs ≤ b := compute_score h
  omega

/-- This applies in particular to every prefix of the order in which
`compute` visits the labels, as well as to prefixes in input order. -/
theorem compute_sublist_le (f : Trans k m) (g : Trans s t)
    (menu : Menu ι n k m s t) {p l : List ι} (sub : p.Sublist l) :
    (compute f g menu p).length ≤
      (2 * radius menu l + 1) * (k+m).choose k * (s+t).choose s := by
  apply (compute_le ..).trans
  have := radius_mono menu sub
  gcongr

/-- At a prescribed score there is no interval factor. -/
theorem arena_le (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :
    (arena menu l d).length ≤ (k+m).choose k * (s+t).choose s := by
  have nd : ((arena menu l d).map State.code).Nodup :=
    (compute_nodup ..).sublist ((List.filter_sublist ..).map _)
  have le := count_codes {d} _ nd (fun _ h =>
    Finset.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp h).2))
  simpa only [Finset.card_singleton,one_mul] using le

end ThreePlane.Compute.LR.DP
