module

public import Schubert.StaircaseCompact
public import Schubert.StaircaseDeformation

@[expose] public section

/-! # Exhaustion and separation of the sheets -/

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology Finset

variable {a : Fin s → ℕ} {C : Cells k m s} {K : Columns k m s} {L : Forms k m s}


namespace Position

variable (H : Position K L a) (total : ∑ i, a i = k*m)

theorem diff_centers {c d : Patterns k m a} (ne : c ≠ d) :
    (H.atPattern total c).center ≠ (H.atPattern total d).center := by
  intro eq
  apply ne
  apply Subtype.ext
  funext i
  ext r
  rw [← (H.atPattern total c).support,← (H.atPattern total d).support,eq]

include H total in
theorem enumeration :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ X : Patterns k m a → Admissible K t,
      (∀ c d, ColumnEq (X c).val (X d).val → c = d) ∧
      ∀ Y : Admissible K t, ∃ c, ColumnEq (X c).val Y.val := by
  classical
  let B := H.atPattern total
  have each (c : Patterns k m a) :
      ∃ X : ℂ → Arr k m s, Tendsto X (𝓝 0) (𝓝 (B c).center) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), Normalized K L (X t) ∧ Low t (X t) := by
    obtain ⟨M⟩ := c.property.lift total (B c).support
    exact (B c).exists_near M
  choose X tend good using each
  choose U hu unique using fun c => (B c).unique_near c.property total
  have close (c) : ∀ᶠ t in 𝓝 (0:ℂ), (t,X c t) ∈ U c :=
    (tendsto_id.prodMk_nhds (tend c)).eventually (hu c)
  have diff (c d : Patterns k m a) : ∀ᶠ t in 𝓝 (0:ℂ), X c t = X d t → c = d := by
    by_cases h : c = d
    · exact Eventually.of_forall fun _ _ => h
    have dl := (tend c).sub (tend d)
    filter_upwards [dl.eventually_ne (sub_ne_zero.mpr (H.diff_centers total h))] with t ht
    intro he
    exact (ht (sub_eq_zero.mpr he)).elim
  have cut := H.compact total U hu
  have pr : ∀ᶠ t in 𝓝 (0:ℂ), ∀ c d, X c t = X d t → c = d :=
    eventually_all.mpr fun c => eventually_all.mpr (diff c)
  filter_upwards [eventually_all.mpr good,
    (eventually_all.mpr close).filter_mono nhdsWithin_le_nhds,
    pr.filter_mono nhdsWithin_le_nhds, cut.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hclose sep part nt
  refine ⟨fun c => ⟨X c t,normalized_nonzero (ht c).1,(ht c).1.1,(ht c).2⟩,?_,?_⟩
  · exact fun c d e => sep c d (normalized_col (ht c).1 (ht d).1 e)
  · intro Y
    obtain ⟨Z,hz,ce,lo⟩ := to_sphere Y
    obtain ⟨hn,c,hc⟩ := part Z hz nt lo
    have eq : X c t = normed L Z :=
      unique c t nt _ _ (hclose c) hc (ht c).1 (normed_normal hz.1 hn)
        (ht c).2 (low_smul lo (fun i => (L i (Z i))⁻¹))
    refine ⟨c,?_⟩
    change ColumnEq (X c t) Y.val
    rw [eq]
    intro i
    obtain ⟨d,nd,ed⟩ := ce i
    refine ⟨(L i (Z i))⁻¹ * d,mul_ne_zero (inv_ne_zero (hn i)) nd,?_⟩
    rw [mul_smul,← ed]
    rfl

end Position

end Schubert.Staircase
