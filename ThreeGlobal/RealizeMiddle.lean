module

public import ThreeGlobal.RealizeUnmix

/-!
# The middle triangular block is the induced flag

Order the coordinates as complement of the interval, residual
space, and kernel. The middle triangular block then supplies the
independent flag in the residual space.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Bridge ThreePlane.Frame ThreePlane.Profile Module Submodule

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {d q n : ℕ}

def mid (h : q+n ≤ d) (j : Fin n) : Fin d := ⟨q+j.val,by omega⟩

theorem mid_inj (h : q+n ≤ d) : Function.Injective (mid h) := by
  intro i j eq
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

def innerEntries (h : q+n ≤ d) (x : Values L ι (Fin d) d) : Values L ι (Fin n) n :=
  fun a => x (a.1,mid h a.2.1,mid h a.2.2)

def innerCoordinates (h : q+n ≤ d) (x : Short L ι d (q+n)) (a : ↥(strictIndices ι n)) :=
  innerEntries h (fill x) a.val

theorem inner_free (h : q+n ≤ d) {x : Short L ι d (q+n)}
    (hi : AlgebraicIndependent K x) : AlgebraicIndependent K (innerCoordinates h x) := by
  let f : ↥(strictIndices ι n) → Entry ι (Fin (q+n)) d :=
    fun a => (a.val.1,mid (le_refl (q+n)) a.val.2.1,mid h a.val.2.2)
  have inj : Function.Injective f := by
    intro a b he
    have a₁ := congrArg Prod.fst he
    have a₂ := congrArg (fun u => u.2.1) he
    have a₃ := congrArg (fun u => u.2.2) he
    exact Subtype.ext (Prod.ext a₁ (Prod.ext (mid_inj (le_refl (q+n)) a₂) (mid_inj h a₃)))
  have eq : innerCoordinates h x = x ∘ f := by
    funext a
    unfold innerCoordinates innerEntries fill
    rw [dite_eq_left (show (mid h a.val.2.1).val < q+n from (mid (le_refl (q+n)) _).isLt)]
    rfl
  rw [eq]
  exact hi.comp f inj

theorem inner_cell (h : q+n ≤ d) (x : Short L ι d (q+n)) :
    cellFrame (cellOver L (innerCoordinates h x)) = cellFrame (innerEntries h (fill x)) := by
  apply cellFrame_congr
  intro a
  rw [cellOver_strict,Algebra.algebraMap_self_apply]
  rfl

theorem cell_prefix_zero (x : Values L ι (Fin d) d) (i : ι) {t : ℕ} (ht : t ≤ d)
    {v : Vector L d} (mem : v ∈ flag (cellFrame x i) t)
    (zero : ∀ a : Fin d, a.val < t → v a = 0) : v = 0 := by
  rw [flag,step,cellFrame,basisOfColumns_coe] at mem
  have eq : (lower x i '' {j | j.val < t}) = Set.range (lower x i ∘ Fin.castLE ht) := by
    ext u
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j.val,hj⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨_,j.isLt,rfl⟩
  rw [eq,mem_span_range_iff_exists_fun] at mem
  obtain ⟨c,rfl⟩ := mem
  let y : Values L ι (Fin t) t := fun a => x (a.1,Fin.castLE ht a.2.1,Fin.castLE ht a.2.2)
  have sub (u v : Fin t) : lower y i u v = lower x i (Fin.castLE ht u) (Fin.castLE ht v) := by
    simp [lower,y,(Fin.castLE_injective ht).eq_iff]
  have rel : ∑ j, c j • lower y i j = 0 := by
    funext a
    have z := zero (Fin.castLE ht a) a.isLt
    rw [Finset.sum_apply] at z ⊢
    simpa only [Pi.smul_apply,sub,Function.comp_apply,Pi.zero_apply] using z
  have hc := Fintype.linearIndependent_iff.mp (lower_independent y i) c rel
  simp [hc]

end ThreePlane.Exchange.Realize
