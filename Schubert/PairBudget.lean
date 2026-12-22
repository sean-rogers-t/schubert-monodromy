module

public import Schubert.PairCoordinates

@[expose] public section

/-!
# Exact dimension deficit for two distinct solutions

Write k, m for the graph dimensions, r for the rank of the difference,
S for the shared marks and s for their number. The deficit in coordinates
relative to a single solution is
  (k - r - s) (m - r) + ∑ i ∈ S, (m - a i).
No expected-dimension hypothesis for a pair stratum is needed.
-/

noncomputable section
namespace Schubert.Pair
open FrameMap Matrix

universe u
variable {K α β ι : Type u} [Field K] [Fintype β] [Fintype α] {a : ι → ℕ}
  {z w : SFrame K α β a} {J : Finset α} {S : Finset ι} {p : Pivot β a S}

namespace Chart
variable [DecidableEq α]

theorem shared_count_le (c : Chart z w J S p) (h : Boundary.BasisPosition w.2.1)
    [Fintype ι] (hs : Fintype.card α ≤ Fintype.card ι) (ne : w.1.1 ≠ z.1.1) :
    S.card + J.card ≤ Fintype.card α := by
  by_cases hS : Fintype.card α ≤ Fintype.card S
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hS
    obtain ⟨b,hb⟩ := h (e.trans (Function.Embedding.subtype _))
    have hD : (w.1.1 - z.1.1).mulVecLin = 0 := by
      apply b.ext
      intro j
      rw [hb,LinearMap.zero_apply]
      exact c.shared_mem (e j)
    exact (ne (sub_eq_zero.mp (Matrix.mulVecLin_injective (hD.trans
      Matrix.mulVecLin_zero.symm)))).elim
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (le_of_not_ge hS)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hs
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair (g ∘ f) (Subtype.val : S → ι)
    (g.injective.comp f.injective) Subtype.val_injective
  obtain ⟨b,hb⟩ := h (g.trans u.toEmbedding)
  have ind : LinearIndependent K (fun i : S => w.2.1 i.val) := by
    have eq : b ∘ f = fun i : S => w.2.1 i.val := by
      funext i
      rw [Function.comp_apply,hb]
      exact congrArg w.2.1 (hu i)
    exact eq ▸ b.linearIndependent.comp f f.injective
  let V := LinearMap.ker (w.1.1 - z.1.1).mulVecLin
  have dims := (LinearIndependent.of_comp V.subtype (v:=fun i : S =>
    (⟨w.2.1 i.val,c.shared_mem i⟩ : V)) ind).fintype_card_le_finrank
  rw [Fintype.card_coe] at dims
  exact (Nat.add_le_add_right dims _).trans c.factor.ker_dim.le


end Chart

private theorem budget (g k m s r n l u v x y t : ℕ)
    (hu : k = r + s + u) (hv : m = r + v) (hn : n = s + l)
    (hxy : x + y + k * m = n * m) (ht : t + l = y) :
    (g + (m * r + (r * (k - r) + (s * (k - r) +
      (m * x + (l * k + (y + m * t))))))) + u * v + x =
      k * n + (x + y) * m + g := by
  rw [show k - r = s + u by omega]
  apply Nat.add_right_cancel (m:=n * m)
  conv_rhs => rhs; rw [← hxy]
  rw [hu,hv,hn,← ht]
  ring

variable [Fintype ι]

theorem card_inputs (hm : 0 < Fintype.card β) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    Fintype.card α ≤ Fintype.card ι := by
  apply (Nat.mul_le_mul_right_iff hm).mp
  rw [← total]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cap i)).trans (by simp)

theorem slot_count (J : Finset α) (S : Finset ι) (p : Pivot β a S)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (hs : S.card + J.card ≤ Fintype.card α) (hr : J.card ≤ Fintype.card β) :
    Nat.card (Slots J S p) +
      (Fintype.card α - J.card - S.card) * (Fintype.card β - J.card) +
      (∑ i : S, (Fintype.card β - a i.val)) = Nat.card (SrcIdx α β a) := by
  classical
  let d := fun i => Fintype.card β - a i
  have split : (∑ i : S, d i.val) + (∑ i : Rest S, d i.val) = ∑ i, d i := by
    rw [← Equiv.sum_comp (Equiv.sumCompl (fun i => i ∈ S)) d,Fintype.sum_sum_type]
    rfl
  have sum : (∑ i : S, d i.val) + (∑ i : Rest S, d i.val) +
      Fintype.card α * Fintype.card β = Fintype.card ι * Fintype.card β := by
    rw [split,← total,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : ι, Fintype.card β :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (cap i)
      _ = _ := by simp
  have tails : (∑ i : Rest S, (d i.val - 1)) + Fintype.card (Rest S) =
      ∑ i : Rest S, d i.val := by
    rw [show Fintype.card (Rest S) = ∑ _ : Rest S, 1 by simp,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (Fin.pos (p i))
  have rest (I : Finset α) : Fintype.card (Rest I) = Fintype.card α - I.card := by
    unfold Rest
    rw [Fintype.card_subtype_compl (fun j => j ∈ I),Fintype.card_coe]
  have ambient : Fintype.card ι = S.card + Fintype.card (Rest S) := by
    unfold Rest
    rw [Fintype.card_subtype_compl (fun i => i ∈ S),Fintype.card_coe,
      Nat.add_sub_of_le S.card_le_univ]
  have sib (i : Rest S) : Fintype.card {j // j ≠ p i} = d i.val - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = p i),Fintype.card_subtype_eq,Fintype.card_fin]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  change Fintype.card (Slots J S p) + _ + _ =
    Fintype.card (((α × ι) ⊕ (Σ i, Fin (d i)) × β) ⊕ Extra α β a)
  unfold Slots
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,rest,sib,← Finset.mul_sum]
  rw [← split]
  exact budget _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) ambient sum tails

end Schubert.Pair
