module

public import ThreeGlobal.ExchangeSimplifyOptimize

/-!
# The first marked row among ties

At the first label the dynamic program chooses the earliest possible
row among all maximizing choices. This lets us certify the exact smaller
instance on an asymmetric extension.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify.Common

variable {k d : ℕ} {w : Fin (k+1) → ℕ} {prev : Table d k} {t : Fin (k+1)}

private theorem ordered (w : Fin (k+1) → ℕ) (prev : Table d k) (t : Fin (k+1)) :
    (choices w prev t).Pairwise (fun x y => x.indices 0 ≤ y.indices 0) := by
  rw [choices]
  refine (List.pairwise_le_finRange (k+1)).filterMap _ ?_
  intro i j le x hx y hy
  split at hx
  · obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp hx
    split at hy
    · obtain ⟨e,_,rfl⟩ := Option.map_eq_some_iff.mp hy
      exact le
    contradiction
  contradiction

private theorem chosen {x y : Choice (d+1) k}
    (hx : (choices w prev t).argmax Choice.value = some x)
    (hy : y ∈ choices w prev t) (le : x.value ≤ y.value) :
    x.indices 0 ≤ y.indices 0 := by
  classical
  have mem : x ∈ choices w prev t := List.argmax_mem (f := Choice.value) hx
  have pos : (choices w prev t).idxOf x ≤ (choices w prev t).idxOf y :=
    List.index_of_argmax (f := Choice.value) hx le
  rcases pos.eq_or_lt with eq|lt
  · rw [(List.idxOf_inj mem).mp eq]
  have h := List.pairwise_iff_getElem.mp (ordered w prev t) _ _
    (List.idxOf_lt_length_of_mem mem) (List.idxOf_lt_length_of_mem hy) lt
  simpa only [List.getElem_idxOf] using h

theorem maximize_head {a : Fin (d+1) → Fin (k+1) → ℕ} {x : Choice (d+1) k}
    {r : Fin (d+1) → Fin (k+1)} (hit : maximize a = some x)
    (pay : cost r = k) (large : x.value ≤ value a r) : x.indices 0 ≤ r 0 := by
  let j := r 0
  let tail := fun i : Fin d => r i.succ
  have eq : r = Fin.cons j tail := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [eq,cost_cons] at pay
  have le : k - j.val ≤ (Fin.last k).val := by rw [Fin.val_last]; omega
  have rest : cost tail = (spare (Fin.last k) j).val := by
    dsimp only [spare,Fin.val_last]
    omega
  obtain ⟨c,hc,score⟩ := table_maximal (fun i => a i.succ) _ _ rest
  have hmem : c.prepend (a 0) j ∈ choices (a 0) (table k d (fun i => a i.succ)) (Fin.last k) :=
    mem_choices.mpr ⟨j,c,le,hc,rfl⟩
  rw [maximize,table,Vector.getElem_ofFn] at hit
  rw [eq,value_cons] at large
  exact chosen hit hmem (large.trans (Nat.add_le_add_left score _))

end ThreePlane.Exchange.Simplify.Common
