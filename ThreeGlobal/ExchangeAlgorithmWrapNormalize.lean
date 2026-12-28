module

public import ThreeGlobal.ExchangeAlgorithmWrapComplete

/-!
# Recognizing four-rectangle extensions written with trailing zeros

Validate before deleting zeros. In particular an overlong list of zero
rows retains the diagnostic of the raw reference classifier.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Extension

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Duality
open Wreath ThreePlane.Compute

variable {k m j w : ℕ} {l all : Partitions} {xs : Levels}

def trim : List ℕ → List ℕ
  | [] => []
  | x :: t =>
    let u := trim t
    if x = 0 ∧ u = [] then [] else x :: u

theorem trim_length (l : List ℕ) : (trim l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    dsimp only [trim]
    split
    · exact Nat.zero_le _
    simpa using ih

theorem trim_row (l : List ℕ) (i : ℕ) : (trim l)[i]?.getD 0 = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x t ih =>
    dsimp only [trim]
    split
    next h =>
      obtain ⟨rfl,ht⟩ := h
      cases i with
      | zero => rfl
      | succ i => simp [← ih i,ht]
    cases i with
    | zero => rfl
    | succ i => simpa using ih i

theorem trim_replicate (ht : 0 < w) :
    trim (List.replicate j w) = List.replicate j w := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ,trim,ht.ne',ih]

theorem trim_added (hw : 0 < w) (k m j : ℕ) (l : Partitions) :
    (added k m j w l).map trim = added k m j w (l.map trim) := by
  simp [added,trim_replicate hw,trim_replicate (show 0 < m+w by omega)]

theorem trim_eq (v : ValidInput k m l) :
    Compute.classify k m (l.map trim) = Compute.classify k m l := by
  obtain ⟨ht,s⟩ := (validInput_iff ..).mp v
  let e : Fin l.length ≃ Fin (l.map trim).length := finCongr (by rw [List.length_map])
  have same (i : Fin l.length) : rows k (l.map trim) (e i) = rows k l i := by
    funext j
    simp only [rows,List.get_eq_getElem,List.getElem_map,trim_row]
    rfl
  have s' : Shape (rows k (l.map trim)) (k+m) m := by
    refine ⟨s.size,?_,?_,?_⟩
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [same]
      exact s.rows i
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [same]
      exact s.bound i
    rw [← s.area]
    exact (Fintype.sum_equiv e _ _ fun i => by rw [same]).symm
  have v' : ValidInput k m (l.map trim) := by
    refine (validInput_iff ..).mpr ⟨?_,s'⟩
    intro p hp
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp hp
    exact (trim_length t).trans (ht t h)
  let C := AlgebraicClosure ℚ
  obtain ⟨f,hf⟩ := relabel C s s' e same
  rw [classify_valid v',classify_valid v]
  change answer (compute s') = answer (compute s)
  cases h : compute s with
  | none =>
    have eq := (compute_eq_none C s).mp h
    rw [(compute_eq_none C s').mpr ((Nat.card_congr f).symm.trans eq)]
  | some ys =>
    have g := ((compute_eq_some C s ys).mp h).1.transfer hf
    rw [(compute_eq_some C s' ys).mpr ⟨g,(incidence_tower_iff C s').mpr g⟩]

def normalized (k m : ℕ) (l : Partitions) : Answer :=
  match validate k m l with
  | some err => .invalid err
  | none => fast k m (l.map trim)

theorem normalized_eq (k m : ℕ) (l : Partitions) :
    normalized k m l = Compute.classify k m l := by
  rw [normalized]
  split
  next err h => exact ((classify_invalid ..).mpr h).symm
  next h => exact (fast_eq ..).trans (trim_eq ((validate_iff_validInput ..).mp h))

end ThreePlane.Exchange.Algorithm.Extension
