module

public import ThreeGlobal.ExchangeLRProductComplete

/-! Store one maximizing witness for every state of a finite dynamic program. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable {A B : Type} [DecidableEq B] [Hashable B]
    (key : A → B) (value : A → ℤ)

def better (x : A) (y : Option A) :=
  match y with
  | none => x
  | some z => if value x < value z then z else x

def table (l : List A) : Std.HashMap B A :=
  l.foldr (fun x m => m.insert (key x) (better value x m[key x]?)) ∅

def compact (l : List A) := (table key value l).toList.map Prod.snd

theorem entry (x : A) (l : List A) (b : B) :
    (table key value (x :: l))[b]? =
      if key x = b then some (better value x (table key value l)[b]?)
      else (table key value l)[b]? := by
  rw [show table key value (x :: l) =
      (table key value l).insert (key x) (better value x (table key value l)[key x]?)
        from rfl,Std.HashMap.getElem?_insert]
  split
  next h => rw [beq_iff_eq] at h; subst b; simp
  next h => simp only [beq_iff_eq] at h; rw [ite_eq_right h]

variable {key value} {l : List A} {x : A} {b : B}

theorem found (h : (table key value l)[b]? = some x) : x ∈ l ∧ key x = b := by
  induction l generalizing x with
  | nil => simp [table] at h
  | cons a l ih =>
    rw [entry] at h
    split at h
    next he =>
      rw [Option.some.injEq] at h
      subst x
      unfold better
      split
      · exact ⟨List.mem_cons_self,he⟩
      next y hy =>
        split
        · exact ⟨List.mem_cons_of_mem _ (ih hy).1,(ih hy).2⟩
        exact ⟨List.mem_cons_self,he⟩
    exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem kept (h : x ∈ compact key value l) : x ∈ l := by
  obtain ⟨⟨b,y⟩,hy,rfl⟩ := List.mem_map.mp h
  exact (found (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hy)).1

theorem improve (key : A → B) (value : A → ℤ) (h : x ∈ l) :
    ∃ y ∈ compact key value l, key y = key x ∧ value x ≤ value y := by
  suffices p : ∃ y, (table key value l)[key x]? = some y ∧ value x ≤ value y by
    obtain ⟨y,hy,le⟩ := p
    exact ⟨y,List.mem_map.mpr ⟨_,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hy,rfl⟩,
      (found hy).2,le⟩
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [entry]
    rcases List.mem_cons.mp h with rfl|h
    · rw [ite_eq_left rfl]
      refine ⟨_,rfl,?_⟩
      unfold better
      split
      · exact le_rfl
      split <;> omega
    obtain ⟨z,hz,le⟩ := ih h
    rw [hz]
    split
    · refine ⟨_,rfl,?_⟩
      rw [better]
      split <;> omega
    exact ⟨z,rfl,le⟩

end ThreePlane.Compute.LR.DP
