module

public import Schubert.BGenScalar
public import Schubert.BAltIdentity
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The count of distinct branch values

The branch set, pencil and total space are those of the one-input theorem.
Both numerical answers below use only integral Schubert numbers.
-/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag OneInput Global BCut BVal
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

/-- The adjunction expression for the canonical degree of the relaxed curve. -/
def canonical (k m : ℕ) (b : ι → ℕ) : ℤ :=
  ((Fintype.card ι : ℤ) - k - m) * h k m b + ∑ j, ((b j : ℤ) - 1) * q k m b j

/-- The genus prediction is a signed expression. No truncation is used. -/
def g (k m : ℕ) (b : ι → ℕ) : ℤ :=
  1 + ((Fintype.card ι : ℤ) - k) * h k m b - ∑ j, (q k m b j : ℤ)

/-- Half the number of branch values, independent of the degree in the
moving direction once the other relaxed degrees are given. -/
def half (k m : ℕ) (a : ι → ℕ) (i : ι) : ℤ :=
  ((Fintype.card ι : ℤ) - k) * h k m (reduced a i) -
    ∑ j ∈ Finset.univ.erase i, (q k m (reduced a i) j : ℤ)

theorem q_eq (k m : ℕ) [NeZero k] (b : ι → ℕ) (j : ι) :
    q k m b j = Presentation.number k m (raiseAt b j) := by
  unfold q
  split
  · rfl
  next e => exact (BAlt.too_large k m b j (le_of_not_gt e)).symm

theorem canonical_eq (k m : ℕ) [NeZero k] (b : ι → ℕ) :
    canonical k m b = 2 * g k m b - 2 := by
  have id : ∑ j, ((b j : ℤ)+1)*q k m b j =
      ((Fintype.card ι : ℤ)+m-k)*h k m b := by
    simp_rw [q_eq]
    exact BAlt.identity k m b
  simp only [canonical,g,sub_mul,one_mul,Finset.sum_sub_distrib]
  simp only [add_mul,one_mul,Finset.sum_add_distrib] at id
  linear_combination id

theorem half_eq (k m : ℕ) (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ m) (i : ι) :
    half k m a i = g k m (reduced a i) - 1 + Presentation.number k m a := by
  rw [half,g,← Finset.add_sum_erase _ (fun j => (q k m (reduced a i) j : ℤ)) (Finset.mem_univ i),
    qi k m pos cap i]
  omega

theorem branch_count (P : Flag ℂ α β a i) (H : PencilTheorem P d)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (hm : 0 < Fintype.card β)
    (C : Cuts P) (sm : Smooth P) :
    ((branchValues P).ncard : ℤ) =
      canonical (Fintype.card α) (Fintype.card β) (reduced a i) +
        2 * (Presentation.number (Fintype.card α) (Fintype.card β) a : ℤ) := by
  have clean : Clean P := ⟨C.avoids,C.lines⟩
  obtain ⟨S⟩ := sections pos cap hm C
  obtain ⟨e⟩ := orientation P pos cap total
  obtain ⟨ψ⟩ := wedge P
  have loc (z : Total P) :
      LocalOrderOff (S.ratio ψ e) S.bad z (S.order z) := by
    rcases H.local_power cap total z with ⟨reg,pow⟩|⟨bad,pow⟩
    · obtain ⟨A⟩ := disk_of_power pow
      exact S.local_order ψ e pos cap hm (tot pos total i) clean sm z 1 A (Or.inl rfl)
        (by rw [ite_eq_right (show z ∉ ram P from not_not.mpr reg)])
    obtain ⟨A⟩ := disk_of_power pow
    exact S.local_order ψ e pos cap hm (tot pos total i) clean sm z 2 A (Or.inr rfl)
      (by rw [ite_eq_left (show z ∈ ram P from bad)])
  let := H.compact
  have sum := degree_zero_off (S.ratio ψ e) S.order S.bad S.bad_finite loc
  have hr := ram_count H
  have eq := balance i (reduced a i) (Fintype.card α) (Fintype.card β) (Fintype.card ι)
    (ram P) (fun j => cut P (S.sl j).T) (cut P S.T) hr.1
    (fun j => (S.sl j).finite) S.finite sum
  simp only [hr.2,S.count,fun j => (S.sl j).count] at eq
  rw [qi (Fintype.card α) (Fintype.card β) pos cap i] at eq
  exact eq

/-- A single open for the incidence, cuts and differentials. -/
theorem general_data (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (i : ι) :
    ∃ U : Set (Flag ℂ α β a i), General U ∧
      ∀ P ∈ U, PencilTheorem P (Presentation.number (Fintype.card α) (Fintype.card β) a) ∧
        Cuts P ∧ Smooth P := by
  obtain ⟨U,gen,ok⟩ := BCut.general hk hm pos cap total i
  obtain ⟨Z,nz,op,sm⟩ := smooth_open hk hm pos cap total i
  rw [Special.count hk hm cap total ℂ] at ok
  refine ⟨U ∩ Z,general_inter hk pos cap gen ((PenZariski.openFlags_iff _).mp op) nz,?_⟩
  rintro P ⟨hP,hZ⟩
  obtain ⟨H,C⟩ := ok P hP
  exact ⟨H,C,sm P hZ⟩

/-- No incidence, genericity, auxiliary cut or transversality hypotheses supplied
by the caller. The expression counts branch values without multiplicities. -/
theorem general_count (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (i : ι) :
    ∃ U : Set (Flag ℂ α β a i), General U ∧
      ∀ P ∈ U, PencilTheorem P (Presentation.number (Fintype.card α) (Fintype.card β) a) ∧
        ((branchValues P).ncard : ℤ) = 2 * half (Fintype.card α) (Fintype.card β) a i := by
  obtain ⟨U,gen,ok⟩ := general_data hk hm pos cap total i
  let := (⟨hk.ne'⟩ : NeZero (Fintype.card α))
  refine ⟨U,gen,fun P hP => ?_⟩
  obtain ⟨H,C,sm⟩ := ok P hP
  refine ⟨H,?_⟩
  rw [branch_count P H pos cap total hm C sm,canonical_eq,half_eq _ _ pos cap i]
  omega

end Schubert.BGen
