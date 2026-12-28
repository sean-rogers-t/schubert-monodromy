module

public import ThreeGlobal.ExchangeLRDiagCompact
public import ThreeGlobal.ExchangeLRSlice

/-!
# Closedness of the Schubert rank tests in a chart

Each cut asks for a lower bound on the intersection dimension, hence
an upper bound on the rank of the concatenated matrices. The same
rank test separates distinct planes, even in different charts.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

open PairSystem Filter Module
open scoped Topology

variable {n k l : ℕ} {p : Fin k → Fin n} {X Y : Mat n k}

theorem chart_closed (p : Fin k → Fin n) : IsClosed {X : Mat n k | Chart p X} :=
  isClosed_eq (continuous_id.matrix_submatrix p id) continuous_const

theorem near_rank {J : Type} [Finite J] (M : Matrix (Fin n) J ℂ) :
    ∀ᶠ N in 𝓝 M, M.rank ≤ N.rank := by
  obtain ⟨t,_,ht⟩ := ThreePlane.Bridge.pick_independent (L := ℂ) M.col
    M.finrank_span_range_col
  let B := M.submatrix id t
  have hB : B.rank = M.rank := by
    rw [← B.finrank_span_range_col]
    exact (congrArg (fun P : Submodule ℂ (Fin n → ℂ) => finrank ℂ P) ht).trans
      M.finrank_span_range_col
  obtain ⟨s,nz⟩ := exists_minor hB
  have c : Continuous (fun N : Matrix (Fin n) J ℂ => (N.submatrix s t).det) :=
    (continuous_id.matrix_submatrix s t).matrix_det
  filter_upwards [(c.continuousAt (x := M)).eventually_ne nz] with N hN
  have e := N.rank_submatrix_le s t
  rwa [Matrix.rank_of_det_ne_zero hN,Fintype.card_fin] at e

theorem continuous_concat :
    Continuous (fun v : Mat n k × Mat n l => v.1.fromCols v.2) := by
  refine continuous_matrix fun i j => ?_
  cases j with
  | inl j => exact continuous_fst.matrix_elem i j
  | inr j => exact continuous_snd.matrix_elem i j

theorem near_distinct (rx : X.rank = k) (ry : Y.rank = k) (h : cols X ≠ cols Y) :
    ∀ᶠ v in 𝓝 (X,Y), v.1.rank = k → v.2.rank = k → cols v.1 ≠ cols v.2 := by
  have hc := continuous_concat.continuousAt (x := (X,Y))
  have le := (join_ne X Y ((cols_dim X).trans rx) ((cols_dim Y).trans ry)).mpr h
  filter_upwards [hc.eventually (near_rank (X.fromCols Y))] with v hv r s
  exact (join_ne v.1 v.2 ((cols_dim _).trans r) ((cols_dim _).trans s)).mp (le.trans hv)

private theorem rank_closed (V : Space n) (r : ℕ) (p : Fin k → Fin n) :
    IsClosed {X : Mat n k | Chart p X ∧ r ≤ finrank ℂ ↥(cols X ⊓ V)} := by
  obtain ⟨Y,eq⟩ := matrix_exists V rfl
  rw [← eq]
  apply isClosed_of_closure_subset
  intro X h
  have a : Chart p X := (chart_closed p).closure_subset
    (closure_mono (show {Z : Mat n k | Chart p Z ∧ r ≤ finrank ℂ ↥(cols Z ⊓ cols Y)} ⊆
      {Z | Chart p Z} from fun _ he => he.1) h)
  have hc : Continuous (fun Z : Mat n k => Z.fromCols Y) :=
    continuous_concat.comp (continuous_id.prodMk continuous_const)
  have near := (hc.continuousAt (x := X)).eventually (near_rank (X.fromCols Y))
  obtain ⟨⟨Z,hz'⟩,hz⟩ := mem_closure_iff_nhds'.mp h _ near
  have f := join_formula X Y
  have g := join_formula Z Y
  have az : Chart p Z := hz'.1
  have bz : r ≤ finrank ℂ ↥(cols Z ⊓ cols Y) := hz'.2
  change (X.fromCols Y).rank ≤ (Z.fromCols Y).rank at hz
  rw [cols_dim,a.rank] at f
  rw [cols_dim,az.rank] at g
  exact ⟨a,by omega⟩

theorem cuts_closed {ι : Type} (F : ι → Mat n n) (a : ι → Fin k → ℕ) (m : ℕ) :
    ClosedCharts k {H | Slice.cuts F a m H} := by
  intro p
  have eq : {X : Mat n k | Chart p X ∧ Slice.cuts F a m (cols X)} =
      {X | Chart p X} ∩ ⋂ i, ⋂ j : Fin k,
        {X | Chart p X ∧ j.val+1 ≤ finrank ℂ
          ↥(cols X ⊓ Slice.prefix (F i) (prescribedPivots m (a i) j))} := by
    ext X
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Slice.cuts]
    exact ⟨fun h => ⟨h.1,fun i j => ⟨h.1,h.2 i j⟩⟩,fun h => ⟨h.1,fun i j => (h.2 i j).2⟩⟩
  change IsClosed {X : Mat n k | Chart p X ∧ Slice.cuts F a m (cols X)}
  rw [eq]
  exact (chart_closed p).inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    rank_closed _ _ p)

end ThreePlane.Compute.LR.Diag
