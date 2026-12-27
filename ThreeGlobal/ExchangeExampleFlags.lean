module

public import ThreeGlobal.ExchangeExampleGeneric

/-!
# Passing to independent flag coordinates

Triangular factorization of the four independent complete frames gives
a strict lower tuple in the flag chart. It has the required middle
planes and is fixed by every permutation lift fixing the original frames.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Cover

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n N : ℕ}

private theorem mix_map (τ : L ≃ₐ[K] L) (a : ι × Fin n × Fin n → L) (t) :
    mixEntries (τ ∘ a) t = τ (mixEntries a t) := by
  simp [mixEntries,mix,lower,upper,apply_ite τ]

private theorem unmixed [Fintype ι] [IsAlgClosed L] {a : ι × Fin n × Fin n → L}
    (hi : AlgebraicIndependent K a) :
    ∃ y, AlgebraicIndependent K y ∧ mixEntries y = a := by
  have hd : ∀ i j, a (i,j,j) ≠ 0 := fun _ _ => hi.ne_zero _
  have hm : AlgebraicIndependent K (mixEntries a) := by
    apply entries_independent_of_full_trdeg
    rw [unmix_field K hd]
    exact entries_trdeg_lower_bound (x := a) id hi
  obtain ⟨τ,hτ⟩ := match_parameters hm hi
  exact ⟨τ ∘ a,hi.map (f := τ.toAlgHom) τ.injective.injOn,
    funext fun t => (mix_map τ a t).trans (hτ t)⟩

private theorem fixed_unmixed {y : ι × Fin n × Fin n → L}
    (hd : ∀ i j, y (i,j,j) ≠ 0) (τ : L ≃ₐ[K] L)
    (ht : ∀ t, τ (mixEntries y t) = mixEntries y t) (t) : τ (y t) = y t := by
  have h : y t ∈ IntermediateField.adjoin K (Set.range (mixEntries y)) := by
    rw [unmix_field K hd]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self t)
  generalize y t = z at h ⊢
  induction h using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ht i
  | algebraMap k => exact τ.commutes k
  | add _ _ _ _ p q => rw [map_add,p,q]
  | mul _ _ _ _ p q => rw [map_mul,p,q]
  | inv _ _ p => rw [map_inv₀,p]

theorem Data.Free.flags [CharZero K] [IsAlgClosed L] {u : Data N L} (h : u.Free K) :
    ∃ x : ↥(strictIndices (Fin 4) (N+N)) → L, AlgebraicIndependent K x ∧
      Middle (cellFrame (cellOver L x)) u.A u.B u.d ∧
      ∀ τ : L ≃ₐ[K] L, (∀ t, τ (u.entries t) = u.entries t) → ∀ t, τ (x t) = x t := by
  obtain ⟨y,hy,ey⟩ := unmixed h.entries
  have hd : ∀ i j, y (i,j,j) ≠ 0 := fun _ _ => hy.ne_zero _
  let x := fun t : ↥(strictIndices (Fin 4) (N+N)) => y t.val
  have ex : cellFrame (cellOver L x) = cellFrame y := by
    apply cellFrame_congr
    intro t
    rw [cellOver_strict L x t,Algebra.algebraMap_self_apply]
  refine ⟨x,hy.comp _ Subtype.val_injective,?_,?_⟩
  · intro i
    have e : flag (cellFrame y i) N = flag (ThreePlane.Frame.mixed y hd i) N := by
      rw [flag_mixed,flag,step,cellFrame,basisOfColumns_coe]
    rw [ex,e]
    apply flag_middle _ _ (u.C i) (h.invertible i)
    intro j r
    rw [mixed_apply]
    have eq : mix y i (Fin.castAdd N j) r = u.entries (i,Fin.castAdd N j,r) :=
      congrFun ey (i,Fin.castAdd N j,r)
    rw [eq,Data.entries]
    exact join_left _ _ _ _
  intro τ ht t
  rw [← ey] at ht
  exact fixed_unmixed hd τ ht t.val

end ThreePlane.Exchange.Four
