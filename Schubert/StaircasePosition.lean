module

public import Schubert.StaircaseProjection

@[expose] public section

/-!
# Simultaneous interpolation slices at an independent frame

Every support of the minimum possible cardinality is a valid slice.
Use the first column functional on the input plane, extended to the
ambient space, and the same omitted-column tail for every support.
-/

noncomputable section
namespace Schubert.Staircase
open Finset FrameMap Module
open scoped Classical

variable {k m s : ℕ} {a : Fin s → ℕ} (hk : 0 < k) (cap : ∀ i, a i ≤ m)
  (y : Target ℂ (Fin k) (Fin m) (fun j => Fintype.card (Fin m) - a j))
  (hy : AlgebraicIndependent ℚ (tEquiv (a:=a) y))

def FirstForms (L : Forms k m s) : Prop :=
  ∀ i c u, L i (frameCode y i (c,u)) = c

include hk hy in
theorem first_forms : ∃ L, FirstForms y L := by
  choose G hG using fun i => (frameCode y i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (frameCode_inj hk y hy i))
  refine ⟨fun i => LinearMap.toContinuousLinearMap ((LinearMap.fst ℂ ℂ _).comp (G i)),?_⟩
  intro i c u
  exact congrArg Prod.fst (DFunLike.congr_fun (hG i) (c,u))

variable {L : Forms k m s} (hL : FirstForms y L)

include hL in
theorem in_tail (i : Fin s) (x : Fin (k+m) → ℂ) :
    x ∈ tail y i ↔ x ∈ fixed y i ∧ L i x = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨tail_le y i ⟨t,rfl⟩,hL i 0 t⟩
  rintro ⟨hx,h⟩
  rw [fixed_range] at hx
  obtain ⟨⟨c,t⟩,rfl⟩ := hx
  rw [hL i c t] at h
  subst c
  exact ⟨t,rfl⟩

include hL in
theorem in_translate (i : Fin s) (x : Fin (k+m) → ℂ) :
    x - firstCol y i ∈ tail y i ↔ x ∈ fixed y i ∧ L i x = 1 := by
  rw [in_tail y hL,map_sub,sub_eq_zero,show L i (firstCol y i) = 1 from hL i 1 0]
  exact and_congr_left' (Submodule.sub_mem_iff_left _ (firstCol_mem y i))

include hk cap hy in
theorem complements (i : Fin s) (C : Finset (Fin (k+m))) (hc : C.card = k + a i) :
    ∃ P : (Fin (k+m) → ℂ) →L[ℂ] (Fin (k+m) → ℂ),
      (∀ x, (∀ r, r ∉ C → x r = 0) → P x = x) ∧
      (∀ x r, r ∉ C → P x r = 0) ∧ (∀ x, x - P x ∈ tail y i) ∧
      (∀ x, P x = 0 ↔ x ∈ tail y i) :=
  coordinate_complement _ _ (by rw [tail_dim hk y hy i,hc]; have := cap i; omega)
    (by rw [hc]; exact tail_mds cap y hy i)

include hk cap hy hL in
theorem slice_exists (C : Fin s → Finset (Fin (k+m))) (hc : ∀ i, (C i).card = k+a i) :
    Nonempty (Slice (fixed y) L C) := by
  choose P fix ins diff ker using fun i => complements hk cap y hy i (C i) (hc i)
  let U : Arr k m s →L[ℂ] Arr k m s :=
    ContinuousLinearMap.pi fun i => (P i).comp (ContinuousLinearMap.proj i)
  let w : Arr k m s := firstCol y
  refine ⟨⟨U w,U,?_,?_,?_,?_⟩⟩
  · intro i r
    have nz : P i (w i) ≠ 0 := fun h => firstCol_out hk y hy i ((ker i _).mp h)
    have mem : P i (w i) ∈ fixed y i := by
      have h := tail_le y i (diff i (w i))
      exact (Submodule.sub_mem_iff_right _ (firstCol_mem y i)).mp h
    have sub := support_subset (ins i (w i))
    have eq := eq_of_subset_of_card_le sub
      ((hc i).le.trans (fixed_mds cap y hy i _ mem nz))
    change P i (w i) r ≠ 0 ↔ r ∈ C i
    rw [← eq,mem_filter]
    exact (and_iff_right (mem_univ _)).symm
  · exact fun X h => funext fun i => fix i (X i) (h i)
  · exact fun X i => ins i (X i)
  intro X
  have each (i : Fin s) : U X i = U w i ↔ X i ∈ fixed y i ∧ L i (X i) = 1 := by
    change P i (X i) = P i (w i) ↔ _
    rw [← sub_eq_zero,← map_sub,ker]
    exact in_translate y hL i _
  constructor
  · intro h
    have h' (i) := (each i).mp (congrFun h i)
    exact ⟨fun i => (h' i).1,fun i => (h' i).2⟩
  rintro ⟨fit,one⟩
  exact funext fun i => (each i).mpr ⟨fit i,one i⟩

include hk cap hy in
theorem exists_position : ∃ L, Nonempty (Position (fixed y) L a) := by
  obtain ⟨L,hL⟩ := first_forms hk y hy
  refine ⟨L,⟨⟨fixed_mds cap y hy,?_,fun C hc =>
    Classical.choice (slice_exists hk cap y hy hL C hc)⟩⟩⟩
  exact fun i x hx nx h => tail_mds cap y hy i x ((in_tail y hL i x).mpr ⟨hx,h⟩) nx

theorem Slice.idempotent {K : Columns k m s} {C : Fin s → Finset (Fin (k+m))}
    (S : Slice K L C) (X : Arr k m s) : S.P (S.P X) = S.P X :=
  S.fixed _ (S.inside X)

end Schubert.Staircase
