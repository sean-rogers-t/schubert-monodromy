module

public import ThreeGlobal.ExchangeLRJointBasis
public import ThreeGlobal.ExchangeBase

/-!
# A coordinate model for exact mixed intersection dimensions

At a vertex the first packet occupies an initial segment. The second
occupies the common prefix together with a consecutive interval just
after the first packet. Zero lengths are allowed in all four pieces.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {m n : ℕ}

private theorem dimension {p : ℕ → Prop} {r : ℕ}
    (t : Fin r → Fin n) (ht : Function.Injective t)
    (hp : ∀ i : Fin n, p i.val ↔ ∃ j, t j = i) :
    finrank L (coordinatePlane L n p) = r := by
  let f : coordinatePlane L n p →ₗ[L] (Fin r → L) :=
    { toFun := fun x => x.val ∘ t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hpi : p i.val
    · obtain ⟨j,rfl⟩ := (hp i).mp hpi
      exact congrFun h j
    exact (x.property i hpi).trans (y.property i hpi).symm
  have hs : Function.Surjective f := by
    intro y
    let z : Fin n → L := fun i => ∑ j, if i = t j then y j else 0
    have hz : z ∈ coordinatePlane L n p := by
      intro i hi
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hi ((hp i).mpr ⟨j,h.symm⟩))
    refine ⟨⟨z,hz⟩,?_⟩
    funext i
    change z (t i) = _
    simp [z,ht.eq_iff]
  rw [(LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq,finrank_pi,Fintype.card_fin]

private theorem dim_left {l : ℕ} (hl : l ≤ n) :
    finrank L (coordinatePlane L n (leftIndex l)) = l := by
  apply dimension (Fin.castLE hl) (Fin.castLE_injective hl)
  intro i
  exact ⟨fun hi => ⟨⟨i.val,hi⟩,rfl⟩, by rintro ⟨j,rfl⟩; exact j.isLt⟩

def right (l r d j : ℕ) : Prop := j < d ∨ l ≤ j ∧ j < l + (r - d)

private theorem dim_right {l r d : ℕ} (hd : d ≤ l) (he : d ≤ r) (hr : l + (r - d) ≤ n) :
    finrank L (coordinatePlane L n (right l r d)) = r := by
  let t : Fin r → Fin n := fun j =>
    ⟨if j.val < d then j.val else l + (j.val - d), by split <;> omega⟩
  apply dimension t
  · intro i j hij
    have e := congrArg Fin.val hij
    dsimp [t] at e
    apply Fin.ext
    split_ifs at e <;> omega
  intro i
  constructor
  · rintro (hi | ⟨h₁,h₂⟩)
    · exact ⟨⟨i.val,by omega⟩,Fin.ext (ite_eq_left hi)⟩
    · refine ⟨⟨i.val - l + d,by omega⟩,Fin.ext ?_⟩
      dsimp [t]
      split <;> omega
  · rintro ⟨j,rfl⟩
    dsimp [t,right]
    split <;> omega

private theorem inf_left {l r d : ℕ} (hd : d ≤ l) :
    coordinatePlane L n (leftIndex l) ⊓ coordinatePlane L n (right l r d) =
      coordinatePlane L n (leftIndex d) := by
  ext x
  change (∀ i : Fin n, ¬ leftIndex l i.val → x i = 0) ∧
    (∀ i : Fin n, ¬ right l r d i.val → x i = 0) ↔
    ∀ i : Fin n, ¬ leftIndex d i.val → x i = 0
  unfold leftIndex right
  constructor
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases h : i.val < l
    · exact h₂ i (by omega)
    exact h₁ i h
  exact fun h => ⟨fun i hi => h i (by omega),fun i hi => h i (by omega)⟩

theorem coordinate_iff {p q : ℕ → Prop} {M : Matrix (Fin m) (Fin n) L} :
    Carries M (coordinatePlane L n p) (coordinatePlane L m q) ↔
      ∀ i j, M i j ≠ 0 → p j.val → q i.val := by
  constructor
  · intro h i j hn hj
    by_contra hi
    have hx : (Pi.single j 1 : Fin n → L) ∈ coordinatePlane L n p := by
      intro u hu
      exact Pi.single_eq_of_ne (show u ≠ j from fun he => hu (he.symm ▸ hj)) _
    have hz := h _ hx i hi
    rw [Matrix.mulVec_single_one] at hz
    exact hn hz
  · intro h x hx i hi
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : M i j = 0
    · exact mul_eq_zero_of_left hz _
    exact mul_eq_zero_of_right _ (hx j fun hj => hi (h i j hz hj))

variable (l r d : VectorZ ι n)

def feasible (v : ArmVertex ι n) : Prop :=
  0 ≤ d v ∧ d v ≤ l v ∧ d v ≤ r v ∧ l v + r v - d v ≤ (armDim v : ℤ)

instance (v : ArmVertex ι n) : Decidable (feasible l r d v) := by
  unfold feasible
  infer_instance

noncomputable def first (L : Type) [Field L] : Packet ι n L :=
  fun v => coordinatePlane L _ (leftIndex (l v).toNat)

noncomputable def second (L : Type) [Field L] : Packet ι n L :=
  fun v => coordinatePlane L _ (right (l v).toNat (r v).toNat (d v).toNat)

theorem sizes (L : Type) [Field L] (hf : ∀ v, feasible l r d v) (v : ArmVertex ι n) :
    (finrank L (first l L v) : ℤ) = l v ∧
    (finrank L (second l r d L v) : ℤ) = r v ∧
    (finrank L ↥(first l L v ⊓ second l r d L v) : ℤ) = d v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf v
  unfold first second
  rw [dim_left (by omega),dim_right (by omega) (by omega) (by omega),
    inf_left (by omega),dim_left (by omega)]
  omega

theorem feasible_actual (P Q : Packet ι n L) (v : ArmVertex ι n) :
    feasible (rk P) (rk Q) (rk (P ⊓ Q)) v := by
  have h₁ := Submodule.finrank_mono (inf_le_left : P v ⊓ Q v ≤ P v)
  have h₂ := Submodule.finrank_mono (inf_le_right : P v ⊓ Q v ≤ Q v)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (P v) (Q v)
  have hn := Submodule.finrank_le (P v ⊔ Q v)
  rw [finrank_pi,Fintype.card_fin] at hn
  simp only [feasible,rk,Pi.inf_apply]
  omega

end ThreePlane.Exchange.Algorithm.Joint
