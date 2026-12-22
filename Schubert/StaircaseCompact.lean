module

public import Schubert.StaircaseNormalize

@[expose] public section

/-!
# Compactness exhausts all solutions

Independently normalize each column to have norm one. Every possible
limit has a saturated support. On it the affine normalization is defined
and gives the unique center. Compactness makes the estimate uniform.
-/

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology Finset

variable {a : Fin s → ℕ} {C : Cells k m s} {K : Columns k m s} {L : Forms k m s}


abbrev Patterns (k m : ℕ) (a : Fin s → ℕ) :=
  {C : Cells k m s // Valid a C}

namespace Position

variable (H : Position K L a) (total : ∑ i, a i = k*m)

def atPattern (H : Position K L a) (total : ∑ i, a i = k*m)
    (C : Patterns k m a) : Slice K L C.val := H.slice C.val (C.property.card total)

include H total in
theorem center {X : Arr k m s} (hx : X ∈ Sphere K)
    (v : Valid a (supports X)) :
    (∀ i, L i (X i) ≠ 0) ∧
      normed L X = (H.atPattern total ⟨supports X,v⟩).center := by
  have hn (i) : L i (X i) ≠ 0 := by
    intro hi
    have nz : X i ≠ 0 := norm_ne_zero_iff.mp ((hx.2 i).trans_ne one_ne_zero)
    have le : k + a i + 1 ≤ (supports X i).card := H.bigger i _ (hx.1 i) nz hi
    rw [v.card total i] at le
    exact Nat.not_succ_le_self _ le
  let S := H.atPattern total ⟨supports X,v⟩
  have fix : S.P (normed L X) = normed L X := by
    apply S.fixed
    intro i r hr
    have z : X i r = 0 := by_contra fun ne => hr (in_supports.mpr ne)
    simp [normed,z]
  exact ⟨hn,fix.symm.trans ((S.condition _).mpr (normed_normal hx.1 hn))⟩

include H total in
theorem compact (U : Patterns k m a → Set (ℂ × Arr k m s))
    (hu : ∀ c, U c ∈ 𝓝 (0,(H.atPattern total c).center)) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ X ∈ Sphere K, t ≠ 0 → Low t X →
      (∀ i, L i (X i) ≠ 0) ∧ ∃ c, (t,normed L X) ∈ U c := by
  apply compact_sphere.eventually_forall_of_forall_eventually
  intro X hx
  by_cases h : Chain (supports X) (k+1)
  · obtain ⟨x,y,mx,my,hm⟩ := h
    have nz : minor x y (0,X) ≠ 0 := by
      rw [minor_start mx my]
      exact prod_ne_zero_iff.mpr fun j _ => in_supports.mp (hm j)
    filter_upwards [smooth_minor.continuous.continuousAt.eventually_ne nz] with p np
    intro nt lo
    exact (np (minor_zero mx my nt lo)).elim
  have valid : Valid a (supports X) :=
    ⟨fun i => H.size i _ (hx.1 i) (norm_ne_zero_iff.mp ((hx.2 i).trans_ne one_ne_zero)),h⟩
  obtain ⟨hn,eq⟩ := H.center total hx valid
  let c : Patterns k m a := ⟨supports X,valid⟩
  have pu : U c ∈ 𝓝 ((0:ℂ),normed L X) := by rw [eq]; exact hu c
  have pn : ∀ᶠ p : ℂ × Arr k m s in 𝓝 (0,X), ∀ i, L i (p.2 i) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have cv : Continuous (fun p : ℂ × Arr k m s => L i (p.2 i)) :=
      (L i).continuous.comp ((continuous_apply i).comp continuous_snd)
    exact cv.continuousAt.eventually_ne (hn i)
  have pp : ContinuousAt (fun p : ℂ × Arr k m s => (p.1,normed L p.2)) (0,X) :=
    continuousAt_id.prodMap (normed_cont hn)
  filter_upwards [pn,pp.preimage_mem_nhds pu] with p hp hp'
  exact fun _ _ => ⟨hp,c,hp'⟩

end Position

end Schubert.Staircase
