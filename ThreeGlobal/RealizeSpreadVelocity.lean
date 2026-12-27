module

public import ThreeGlobal.RealizeSpread
import Mathlib.Tactic.FinCases

/-!
# Infinitesimal surjectivity for the four outer conditions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open Matrix ThreePlane.Frame ThreePlane.Profile

namespace Spread

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n N d t : ℕ}

variable {x : Raw N → L} {w : Aux n N → L}

theorem small_velocity (hx : AlgebraicIndependent K x)
    (A : Fin 4 → Mat L d N) :
    ∃ u : Mat L d (N+N), ∀ i : Fin 4, i.val < 2 → u * P x i = A i := by
  let J := Four.joinCols (P x 0) (P x 1)
  let H : Mat L d (N+N) := Matrix.of fun i => Fin.append (A 0 i) (A 1 i)
  let u := H * J⁻¹
  have e : u * J = H := by
    rw [show u = H * J⁻¹ from rfl,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
        (pair_det hx (show (0 : Fin 4) ≠ 1 by decide))),Matrix.mul_one]
  refine ⟨u,?_⟩
  intro i hi
  fin_cases i
  · ext a b
    have q := congrArg (fun Y => Y a (Fin.castAdd N b)) e
    simpa only [J,Matrix.mul_apply,Four.join_left,H,of_apply,Fin.append_left] using! q
  · ext a b
    have q := congrArg (fun Y => Y a (Fin.natAdd N b)) e
    simpa only [J,Matrix.mul_apply,Four.join_right,H,of_apply,Fin.append_right] using! q
  · exact (by decide : ¬(2 : Fin 4).val < 2) hi |>.elim
  exact (by decide : ¬(3 : Fin 4).val < 2) hi |>.elim

theorem large_split (hx : AlgebraicIndependent K x) (hw : AlgebraicIndependent K w)
    (Y : Fin 4 → Mat L (n+(N+N)) n) :
    ∃ (z : Mat L (n+(N+N)) n) (c : Fin 4 → Mat L N n) (s : Fin 4 → Mat L n n),
      ∀ i : Fin 2, let j := idx i
                   first x w j * c j + z + Z w * s j = Y j := by
  obtain ⟨a,b,h⟩ := split_aux hw (Y 2 - Y 3)
  obtain ⟨p,q,hb⟩ := split_raw hx b
  let t := a - R w 2 * p - R w 3 * q
  have e : first x w 2 * p + first x w 3 * q + Z w * t = Y 2 - Y 3 := by
    rw [← h,← hb,show first x w 2 = U w * P x 2 + Z w * R w 2 from rfl,
      show first x w 3 = U w * P x 3 + Z w * R w 3 from rfl]
    simp only [t,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_add]
    abel
  refine ⟨first x w 3 * q + Y 3,![0,0,p,-q],![0,0,t,0],?_⟩
  intro i
  fin_cases i
  · change first x w 2 * p + (first x w 3 * q + Y 3) + Z w * t = Y 2
    rw [← sub_add_cancel (Y 2) (Y 3),← e]
    abel
  change first x w 3 * -q + (first x w 3 * q + Y 3) + Z w * (0 : Mat L n n) = Y 3
  rw [Matrix.mul_neg,Matrix.mul_zero]
  abel

theorem velocity (hx : AlgebraicIndependent K x) (hw : AlgebraicIndependent K w)
    (A : Fin 4 → Mat L (n+(N+N)) N) (B : Fin 4 → Mat L (n+(N+N)) n) :
    ∃ (v : Raw N → L) (t : Aux n N → L),
      (∀ i, (if i.val < 2 then U t * P x i + U w * P v i else
        U t * P x i + U w * P v i + (Z t * R w i + Z w * R t i)) = A i) ∧
      ∀ i : Fin 2, let j := idx i
                   A j * D w j + first x w j * D t j + (Z t * S w j + Z w * S t j) = B j := by
  let Y := fun i => (B i - A i * D w i) * (S w i)⁻¹
  obtain ⟨z,c,s,h⟩ := large_split hx hw Y
  obtain ⟨u,hu⟩ := small_velocity hx A
  choose r p hp using fun i => split_aux hw (A i - u * P x i - z * R w i)
  let v : Raw N → L := fun e => if e.1.val < 2 then 0 else
      Fin.append (p e.1 e.2.2) (0 : Fin N → L) e.2.1
  let t : Aux n N → L := Sum.elim (fun a => Fin.append (z a.1) (u a.1) a.2)
    (Sum.elim (fun a => r a.1 a.2.1 a.2.2)
      (Sum.elim (fun a => (c a.1 * S w a.1) a.2.1 a.2.2)
        (fun a => (s a.1 * S w a.1) a.2.1 a.2.2)))
  have eu : U t = u := by ext i j; simp [U,t,basis]
  have ez : Z t = z := by ext i j; simp [Z,t,basis]
  refine ⟨v,t,?_,?_⟩
  · intro i
    rw [eu,ez]
    split
    next hi =>
      have hv : P v i = 0 := by ext a b; simp only [P,v,of_apply,ite_eq_left hi,Matrix.zero_apply]
      rw [hv,Matrix.mul_zero,add_zero,hu i hi]
    next hi =>
      have hv : P v i = p i := by ext a b; simp only [P,v,of_apply,ite_eq_right hi,Fin.append_left]
      rw [hv,show R t i = r i from rfl,← sub_add_cancel (A i) (u * P x i),
        ← sub_add_cancel (A i - u * P x i) (z * R w i),← hp]
      abel
  intro i
  dsimp only
  rw [ez,show D t (idx i) = c (idx i) * S w (idx i) from rfl,
    show S t (idx i) = s (idx i) * S w (idx i) from rfl]
  have g := h i
  dsimp only at g
  have e := congrArg (fun V : Mat L (n+(N+N)) n => V * S w (idx i)) g
  simp only [Y,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (S_det hw _)),Matrix.mul_one] at e
  simp only [Matrix.add_mul,Matrix.mul_assoc] at e
  rw [← sub_add_cancel (B (idx i)) (A (idx i) * D w (idx i)),← e]
  abel

end Spread
end ThreePlane.Exchange.Realize
