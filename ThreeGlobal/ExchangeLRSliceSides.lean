module

public import ThreeGlobal.ExchangeLRSliceCut
public import ThreeGlobal.ExchangeLRDiagReverse

/-! The entire fixed-flag solutions lie in the expected cells. No boundary strata survive. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent
variable {p q : Fin k → Fin n} {X : Mat n k}

abbrev Side (b : Mode) (p : Fin k → Fin n) (F : ι → Mat n n) (a : ι → Fin k → ℕ)
    (m : ℕ) := {X : Mat n k // Tangent.Normal b p X ∧ cuts F a m (cols X)}

theorem left_iff (s : Inside a n m) (hp : StrictMono p) (hq : StrictMono q) (x : Upper q X) :
    cols X ∈ planes (plus (perm (Equiv.refl _)) F) (plus (label p) a) m ↔
      q ≤ p ∧ cuts F a m (cols X) := by
  have base (j : Fin k) :
      j.val+1 ≤ finrank ℂ ↥(cols X ⊓ «prefix» (perm (Equiv.refl _))
          (prescribedPivots m (label p) j)) ↔ q j ≤ p j := by
    rw [coord_rank hq x,label_step s.size hp]
    exact Nat.lt_succ_iff
  constructor
  · intro h
    exact ⟨fun j => (base j).mp (h.2 none j),fun i => h.2 (some i)⟩
  rintro ⟨le,c⟩
  refine ⟨(cols_dim X).trans x.1.rank,?_⟩
  rintro (_|i)
  · exact fun j => (base j).mpr (le j)
  exact c i

theorem right_iff (s : Inside a n m) (hp : StrictMono p) (hq : StrictMono q) (x : Lower q X) :
    cols X ∈ planes (plus (perm Fin.revPerm) F) (plus (dualLabel p) a) m ↔
      p ≤ q ∧ cuts F a m (cols X) := by
  have base (j : Fin k) :
      j.val+1 ≤ finrank ℂ ↥(cols X ⊓ «prefix» (perm Fin.revPerm)
          (prescribedPivots m (dualLabel p) j)) ↔ p j.rev ≤ q j.rev := by
    rw [lower_rank hq x,← label_opp hp,label_step s.size (strict_opp hp)]
    exact Nat.lt_succ_iff.trans Fin.rev_le_rev
  constructor
  · intro h
    refine ⟨fun j => ?_,fun i => h.2 (some i)⟩
    simpa only [Fin.rev_rev] using (base j.rev).mp (h.2 none j.rev)
  rintro ⟨le,c⟩
  refine ⟨(cols_dim X).trans x.1.rank,?_⟩
  rintro (_|i)
  · exact fun j => (base j).mpr (le _)
  exact c i

variable [Fintype ι]

theorem left_count (s : Inside a n m) (hf : Free F) (hp : StrictMono p)
    (e : dim .upper p = total a) :
    Finite (Side .upper p F a m) ∧ Nat.card (Side .upper p F a m) =
      genericDegree ℚ n m (plus (label p) a) := by
  obtain ⟨fin,d⟩ := fixed_degree (Equiv.refl _) (shape_left s hp e) hf
  let f : Side .upper p F a m → ↥(planes (plus (perm (Equiv.refl _)) F) (plus (label p) a) m) :=
    fun x => ⟨cols x.val,(left_iff s hp hp x.property.1).mpr ⟨le_rfl,x.property.2⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext
      (x.property.1.chart.unique y.property.1.chart (congrArg Subtype.val h)),?_⟩
    intro H
    obtain ⟨X,rfl'⟩ := matrix_exists H.val H.property.1
    obtain ⟨q,hq,z,v⟩ := upper_exists ((cols_dim X).symm.trans (by rw [rfl', H.property.1]))
    have eq := (normAt_cols z).trans rfl'
    obtain ⟨le,c⟩ := (left_iff s hp hq v).mp (by rw [eq]; exact H.property)
    have lt := (sharp (b := .upper) s hf hq v c).1
    have hc : codim p = codim q := by
      have := dim_add hp
      have := dim_add hq
      have := codim_le_of_le le
      omega
    obtain rfl := eq_of_codim hp le hc
    exact ⟨⟨_,v,c⟩,Subtype.ext eq⟩
  let D := Equiv.ofBijective f bij
  exact ⟨D.finite_iff.mpr fin,(Nat.card_congr D).trans d⟩

theorem right_count (s : Inside a n m) (hf : Free F) (hp : StrictMono p)
    (e : codim p = total a) :
    Finite (Side .lower p F a m) ∧ Nat.card (Side .lower p F a m) =
      genericDegree ℚ n m (plus (dualLabel p) a) := by
  obtain ⟨fin,d⟩ := fixed_degree Fin.revPerm (shape_right s hp e) hf
  let f : Side .lower p F a m → ↥(planes (plus (perm Fin.revPerm) F) (plus (dualLabel p) a) m) :=
    fun x => ⟨cols x.val,(right_iff s hp hp x.property.1).mpr ⟨le_rfl,x.property.2⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext
      (x.property.1.chart.unique y.property.1.chart (congrArg Subtype.val h)),?_⟩
    intro H
    obtain ⟨X,rfl'⟩ := matrix_exists H.val H.property.1
    obtain ⟨q,hq,z,v⟩ := lower_exists ((cols_dim X).symm.trans (by rw [rfl', H.property.1]))
    have eq := (normAt_cols z).trans rfl'
    obtain ⟨le,c⟩ := (right_iff s hp hq v).mp (by rw [eq]; exact H.property)
    have lt : total a ≤ codim q := (sharp (b := .lower) s hf hq v c).1
    have hc : codim q = codim p := le_antisymm (codim_le_of_le le) (e.trans_le lt)
    obtain rfl := eq_of_codim hq le hc
    exact ⟨⟨_,v,c⟩,Subtype.ext eq⟩
  let D := Equiv.ofBijective f bij
  exact ⟨D.finite_iff.mpr fin,(Nat.card_congr D).trans d⟩

end ThreePlane.Compute.LR.Slice
