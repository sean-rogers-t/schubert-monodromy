module

public import ThreeGlobal.ExchangeComplexitySavingDual
public import ThreeGlobal.ExchangeComplexityScreen

/-!
# Optional supplement. An actual successful screen in all ranks k ≥ 4

Use the full row lists of the preceding explicit family. Both independent
tests fail to exclude a candidate. Validation and the combined sorted test
succeed, and the solver returns the single symmetric level.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving.Example

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place
open Product Product.Atlas Product.Atlas.Family

variable {k m a b h : ℕ}

open Complexity.Screen (accepts solve)

def encode (l : List (Product.Part k m)) := l.map fun x => List.ofFn (get x)

private theorem enc_len (l : List (Product.Part k m)) : (encode l).length = l.length := by
  simp [encode]

private theorem rows_eq (l : List (Product.Part k m)) (i : Fin (encode l).length) :
    Compute.rows k (encode l) i = Product.labels l (finCongr (enc_len l) i) := by
  funext j
  rw [Compute.rows]
  have e : (encode l).get i = List.ofFn (Product.labels l (finCongr (enc_len l) i)) := by
    rw [List.get_eq_getElem]
    exact List.getElem_map (fun x => List.ofFn (get x)) (l := l) (i := i.val) (h := i.isLt)
  rw [e,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]
  rfl

private theorem sum_rows (l : List (Product.Part k m)) (f : (Fin k → ℕ) → ℕ) :
    (∑ i, f (Compute.rows k (encode l) i)) = ∑ i, f (Product.labels l i) := by
  simp only [rows_eq]
  exact Equiv.sum_comp (finCongr (enc_len l)) (fun i => f (Product.labels l i))

private theorem valid (l : List (Product.Part k m)) (ar : (l.map size).sum = k*m) :
    ValidInput k m (encode l) := by
  rw [validInput_iff]
  refine ⟨?_,rfl,?_,?_,?_⟩
  · intro u hu
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    exact List.length_ofFn.le
  · intro i
    rw [rows_eq]
    exact mono _
  · intro i j
    rw [rows_eq]
    exact bound _ _
  exact (sum_rows l (fun v => ∑ j, v j)).trans ((labels_sum _).trans ar)

private theorem read_eq (l : List (Product.Part k m))
    (s : Shape (Compute.rows k (encode l)) (k+m) m) :
    ofShape s (Equiv.refl _) = l := by
  unfold ofShape
  apply List.ext_getElem
  · simp [encode]
  intro j hj hl
  rw [List.getElem_ofFn]
  apply get_injective
  rw [get_ofRows,rows_eq]
  rfl

private theorem encoded_clear (l : List (Product.Part k m)) :
    Saving.check k m (encode l) = Separation.clear (Product.labels l) m l.length := by
  have len : (encode l).length = l.length := (enc_len l)
  rw [Saving.check_eq,Separation.clear,Separation.clear,congrArg Fast.orbitGap len]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  apply forall_congr'
  intro u
  have e : total (Compute.rows k (encode l)) u.val = total (Product.labels l) u.val :=
    sum_rows l (fun v => discount v u.val)
  simp only [Saving.Reject,e]

theorem screen (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) :
    let l := exampleList k m b
    let r := encode l
    let d := Product.degree l
    ValidInput k m r ∧ 1 < d ∧
      ¬Separation.Reject (Compute.rows k r) m 2 ∧
      ¬Separation.Reject (fun i => transpose m (Compute.rows k r i)) k (m-k+2) ∧
      accepts k m r = true ∧ solve k m r = .positive d [(d,1)] := by
  intro l r d
  have ar : (l.map size).sum = k*m := area hk (by omega) (by omega)
  have ok : ValidInput k m r := valid l ar
  have s := ((validInput_iff ..).mp ok).2
  have many : 1 < d := large hk (by omega)
  have c : Saving.check k m r = true := (encoded_clear l).trans (cleared hk hb hm)
  refine ⟨ok,many,?_,?_,?_,?_⟩
  · have e : saving (Compute.rows k r) 2 = saving (Product.labels l) 2 :=
      sum_rows l (fun v => ∑ j, rebate v 2 j)
    rw [Separation.Reject,e]
    exact independent hk hb hm
  · have e : saving (fun i => transpose m (Compute.rows k r i)) (m-k+2) =
        saving (fun i => transpose m (Product.labels l i)) (m-k+2) :=
      sum_rows l (fun v => ∑ j, rebate (transpose m v) (m-k+2) j)
    rw [Separation.Reject,e]
    exact (dual_independent hk hb hm).2
  · rw [Complexity.Screen.accepts,c]
    simp only [Bool.and_true,decide_eq_true_eq]
    omega
  have e : genericDegree ℚ (k+m) m (Compute.rows k r) = d := by
    rw [Product.generic_degree ℚ s (Equiv.refl _), read_eq l s]
  have test : Separation.clear (Compute.rows k r) m (Fintype.card (Fin r.length)) = true := by
    rw [Fintype.card_fin,← Saving.check_eq,c]
  have t := Separation.level s test (show 1 < genericDegree ℚ (k+m) m (Compute.rows k r) by
    rwa [e])
  rw [e] at t
  exact (Complexity.Screen.positive ℚ ..).mpr ⟨ok,by omega,e,t⟩

end ThreePlane.Compute.LR.Separation.Saving.Example
