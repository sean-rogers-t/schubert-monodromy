module

public import ThreeGlobal.ExchangeComplexitySuffix
public import ThreeGlobal.ExchangeComplexityLookup

/-!
# Grade tests forced by a suffix

The previous states and the next grade both contain large families of
distinct shapes. The selected transitions have a singleton left support,
and none of the right products takes an immediate exit. Thus the right
bucket filter is actually requested for each of these states.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

variable {ι : Type} {n k m R B ℓ : ℕ}

def count (R ℓ : ℕ) := (ℓ / R^2 + 1)^(R-1)

theorem count_mono (R : ℕ) : Monotone (count R) := by
  intro a b le
  unfold count
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.div_le_div_right le)) _

private theorem count_of_outputs {A : Type} (hR : 0 < R) (hB : ℓ ≤ B) (xs : List A)
    (key : A → Part R B) (cover : ∀ μ : profile R ℓ, ∃ a ∈ xs, key a = output hB μ) :
    count R ℓ ≤ xs.length := by
  have pick (μ : profile R ℓ) : ∃ j : Fin xs.length, key (xs.get j) = output hB μ := by
    obtain ⟨a,ha,e⟩ := cover μ
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
    exact ⟨j,by rw [hj,e]⟩
  choose f hf using pick
  apply grid_count (ℓ := ℓ) hR
  refine ⟨⟨f,fun μ ν e => output_injective hB ?_⟩⟩
  rw [← hf μ,← hf ν,e]

theorem grade_count (hR : 0 < R) (I : Index R B) (hB : ℓ ≤ B) :
    count R ℓ ≤ (bucket I.layers ((R-1)*ℓ)).length := by
  refine count_of_outputs hR hB _ id (fun μ => ⟨output hB μ,?_,rfl⟩)
  rw [mem_bucket,output_size hR]

/-- A state whose left and right coordinates will force the bucket scan. -/
def active (ℓ : ℕ) (S : DP.State ι n k m R B) : Bool :=
  decide (S.left = emptyPart k m ∧ size S.right = (R-1)*ℓ ∧ ∀ j, get S.right j ≤ ℓ)

theorem active_count [DecidableEq ι] (hR : 0 < R) (menu : DP.Menu ι n k m R B) (l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l) :
    count R l.length ≤ ((states menu l).filter (active l.length)).length := by
  apply count_of_outputs hR hB _ DP.State.right
  intro μ
  obtain ⟨S,hS,e,eq⟩ := present hR menu l hB offered μ
  refine ⟨S,List.mem_filter.mpr ⟨hS,?_⟩,eq⟩
  rw [active,decide_eq_true_eq,eq,output_size hR]
  exact ⟨e,rfl,fun _ => Nat.sub_le ..⟩

theorem forced (hR : 1 < R) (hB : ℓ+1 ≤ B) (pos : 0 < ℓ)
    {S : DP.State ι n k m R B} (hS : active ℓ S)
    {a : DP.Ticket n k m R B} (al : a.left = emptyPart k m) (ar : Column a.right) :
    transition S.left a.left = [emptyPart k m] ∧
      immediate S.right a.right = none ∧
      count R (ℓ+1) ≤ tests S.right a.right := by
  obtain ⟨sl,sr,small⟩ := of_decide_eq_true hS
  have area : size S.right + size a.right = (R-1)*(ℓ+1) := by
    rw [sr,column_size ar,Nat.mul_succ]
  have lt : size S.right + size a.right < R*B := by
    rw [area]
    exact (Nat.mul_lt_mul_of_pos_right (show R-1 < R by omega) (Nat.succ_pos _)).trans_le
      (Nat.mul_le_mul_left _ hB)
  have room : ¬∃ j, B < get S.right j + get a.right j.rev := by
    rintro ⟨j,over⟩
    rw [ar j.rev] at over
    have := small j
    split at over <;> omega
  have right : immediate S.right a.right = none := by
    have p : 0 < size S.right := sr.symm ▸ Nat.mul_pos (show 0 < R-1 by omega) pos
    have q : 0 < size a.right := (column_size ar).symm ▸ (show 0 < R-1 by omega)
    rw [immediate,ite_eq_right p.ne',ite_eq_right q.ne',ite_eq_right lt.not_gt,
      ite_eq_right lt.ne,ite_eq_right room]
  refine ⟨?_,right,?_⟩
  · simp [transition,immediate,sl,al,size_emptyPart]
  rw [tests,right,area]
  exact grade_count (by omega) _ hB

end ThreePlane.Compute.LR.Product.Atlas.Suffix
