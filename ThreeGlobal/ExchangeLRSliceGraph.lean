module

public import ThreeGlobal.ExchangeLRSliceBasis
public import ThreeGlobal.ExchangeLRDiagGraph

/-!
# The nonzero fibers of the graph family

On the punctured line the second group of flags is changed by the
same diagonal matrix. Both directions use actual column spaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module Diag PairSystem

variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {G : κ → Mat n n}
  {a : ι → Fin k → ℕ} {b : κ → Fin k → ℕ} {t : ℂ} {X Y : Mat n k}

def dilate (n : ℕ) (t : ℂ) : Mat n n := Matrix.diagonal fun j : Fin n => t ^ j.val

def family (F : ι → Mat n n) (G : κ → Mat n n) (t : ℂ) : ι ⊕ κ → Mat n n :=
  Sum.elim F (fun i => dilate n t * G i)

theorem dilate_unit (n : ℕ) (ht : t ≠ 0) : IsUnit (dilate n t).det := by
  rw [dilate,Matrix.det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ ht)

theorem graph_image (e : Graph t X Y) :
    cols X = (cols Y).map (dilate n t).mulVecLin := by
  rw [e.cols_eq,scale_eq,map_cols]
  rfl

theorem graph_mem (ht : t ≠ 0) (r : X.rank = k) (e : Graph t X Y) :
    cols X ∈ planes (family F G t) (Sum.elim a b) m ↔
      cuts F a m (cols X) ∧ cuts G b m (cols Y) := by
  have eq : cuts (fun i => dilate n t * G i) b m (cols X) ↔ cuts G b m (cols Y) := by
    rw [graph_image e,change_cuts (dilate_unit n ht)]
  constructor
  · rintro ⟨_,hit⟩
    exact ⟨fun i => hit (.inl i),eq.mp (fun j => hit (.inr j))⟩
  rintro ⟨l,u⟩
  refine ⟨(cols_dim X).trans r,?_⟩
  rintro (i|j)
  · exact l i
  exact eq.mpr u j

theorem graph_rep (ht : t ≠ 0) {H : Plane n}
    (h : H ∈ planes (family F G t) (Sum.elim a b) m) :
    ∃ X Y : Mat n k, X.rank = k ∧ Y.rank = k ∧ Graph t X Y ∧
      cuts F a m (cols X) ∧ cuts G b m (cols Y) ∧ cols X = H := by
  obtain ⟨X,hX⟩ := matrix_exists H h.1
  let Y := (dilate n t)⁻¹ * X
  have rx : X.rank = k := by rw [← cols_dim,hX,h.1]
  have ry : Y.rank = k := (rank_left (unit_inv (dilate_unit n ht)) X).trans rx
  have e : Graph t X Y := by
    refine ⟨1,by rw [Matrix.det_one]; exact isUnit_one,?_⟩
    rw [Matrix.mul_one,scale_eq]
    change X = dilate n t * ((dilate n t)⁻¹ * X)
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (dilate_unit n ht),Matrix.one_mul]
  obtain ⟨l,u⟩ := (graph_mem (F := F) (G := G) (a := a) (b := b) (m := m)
    ht rx e).mp (by rwa [hX])
  exact ⟨X,Y,rx,ry,e,l,u,hX⟩

end ThreePlane.Compute.LR.Slice
