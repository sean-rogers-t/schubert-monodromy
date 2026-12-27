module

public import ThreeGlobal.ExchangeNormalizerBase

/-!
# Uniform orientation in the normalizer

Conjugating a pure base move tests the orientations at a pair of
parents. Transitivity makes the orientation constant on all parents
of one layer. Conversely such choices allow every genuine move to
pass through the given isometry, with new letter permutations.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

namespace Isometries

variable [Fintype Λ]

/-- Every single-fiber exchange isometry normalizes the letter image. -/
theorem letter_move (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (F : Isometries (@Johnson.dist Λ _ j)) (t : Perm Λ) :
    ∃ r, ∀ x, subsetAction Λ j r (F.val x) = F.val (subsetAction Λ j t x) := by
  have letter (p : Perm Λ) :
      subsetAction Λ j (p*t*p⁻¹) * subsetAction Λ j p =
        subsetAction Λ j p * subsetAction Λ j t := by
    rw [← map_mul,inv_mul_cancel_right,map_mul]
  by_cases h : mirrorLevel (Fintype.card Λ) j
  · obtain ⟨p|p,rfl⟩ := (both h.1 h.2).2 F
    · exact ⟨_,fun x => DFunLike.congr_fun (letter p) x⟩
    have move : subsetAction Λ j (p*t*p⁻¹) * (reversed h.2 p).val =
        (reversed h.2 p).val * subsetAction Λ j t := by
      rw [Coordinates.acts,inv_mul_cancel_right]
      change Johnson.mirror h.2 * subsetAction Λ j (p*t) =
        Johnson.mirror h.2 * subsetAction Λ j p * _
      rw [map_mul,mul_assoc]
    exact ⟨_,fun x => DFunLike.congr_fun move x⟩
  obtain ⟨p,rfl⟩ := (only lo hi h).2 F
  exact ⟨_,fun x => DFunLike.congr_fun (letter p) x⟩

end Isometries

variable [Fintype I] [Fintype Λ] [Nonempty (Subsets Λ j)]
    {c : Isometries (@Johnson.dist Λ _ j) → C → Bool}

theorem Numbering.normalizes_assemble (a : Numbering q xs w)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (s : Exact π q (subsetAction Λ j) e ⊥)
    (k : Coordinates (subsetAction Λ j) Johnson.dist c)
    (F : I → Isometries (@Johnson.dist Λ _ j)) (d : Isometries w) :
    (Isometries.assemble e F d).val ∈ Subgroup.normalizer π.range ↔
      (∀ i l, c (F i) = c (F l)) ∧ d.val ∈ Subgroup.normalizer q.range := by
  have := (Numbering.layer a lo hi s).tower.full.finite
  rw [normalizer_iff_move,normalizer_iff_move]
  constructor
  · intro move
    have test (r : Q) : ∃ (v : Q) (p : I → Perm Λ), ∀ i, q v (d.val i) = d.val (q r i) ∧
        ∀ x, subsetAction Λ j (p i) ((F i).val x) = (F (q r i)).val x := by
      obtain ⟨g,hg⟩ := s.backward r (fun _ => 1) (constant_bot _)
      obtain ⟨h,hh⟩ := move g
      obtain ⟨v,p,_,hp⟩ := s.forward h
      have eq (i : I) (x : Subsets Λ j) :
          (q v (d.val i),subsetAction Λ j (p (d.val i)) ((F i).val x)) =
            (d.val (q r i),(F (q r i)).val x) := by
        have same := congrArg e (hh (e.symm (i,x)))
        have at_x := hg i x
        rw [map_one,Perm.one_apply] at at_x
        rw [hp.apply,Isometries.assemble_apply,← e.symm_apply_eq.mpr at_x.symm,
          Isometries.assemble_apply] at same
        exact same
      obtain ⟨x⟩ := (inferInstance : Nonempty (Subsets Λ j))
      exact ⟨v,p ∘ d.val,fun i => ⟨(Prod.mk.inj (eq i x)).1,
        fun y => (Prod.mk.inj (eq i y)).2⟩⟩
    constructor
    · intro i l
      obtain ⟨r,rfl⟩ := a.tower.full.transitive i l
      obtain ⟨_,p,hp⟩ := test r
      exact (k.fibers _ _).mpr ⟨p i,(hp i).2⟩
    intro r
    obtain ⟨v,_,hv⟩ := test r
    exact ⟨v,fun i => (hv i).1⟩
  rintro ⟨uniform,base⟩ g
  obtain ⟨r,t,_,hg⟩ := s.forward g
  obtain ⟨v,hv⟩ := base r
  have exists_letter (i : I) : ∃ p, ∀ x, subsetAction Λ j p ((F i).val x) =
      (F (q r i)).val (subsetAction Λ j (t i) x) := by
    obtain ⟨l,hl⟩ := (k.fibers _ _).mp (uniform i (q r i))
    obtain ⟨m,hm⟩ := Isometries.letter_move lo hi (F (q r i)) (t i)
    exact ⟨m*l,fun x => by rw [map_mul,Perm.mul_apply,hl,hm]⟩
  choose p hp using exists_letter
  obtain ⟨h,hh⟩ := s.backward v (p ∘ d.val.symm) (constant_bot _)
  refine ⟨h,fun y => e.injective ?_⟩
  obtain ⟨⟨i,x⟩,rfl⟩ := e.symm.surjective y
  rw [hh.apply,Isometries.assemble_apply,← e.symm_apply_eq.mpr (hg i x).symm,
    Isometries.assemble_apply]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,hv,hp]

end ThreePlane.Exchange.Wreath
