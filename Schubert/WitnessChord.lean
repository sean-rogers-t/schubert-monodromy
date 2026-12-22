module

public import Schubert.WitnessNewton
public import Schubert.MatrixModel
public import Schubert.IncidenceCoordinates

@[expose] public section

/-! # The exact divided difference of the marked incidence equations

For a fixed input frame we have graph matrix X and mark coefficients l.
Between two points p and q the difference is the augmented block with
the upper marks evaluated at p and the projected tails evaluated at q.
This works over arbitrary commutative rings and uses no division.
-/

noncomputable section
namespace Schubert.Witness
open FrameMap Augmented Matrix

variable {α β ι R A : Type*} [CommRing R] [CommRing A] [Fintype β] {a : ι → ℕ}

abbrev TargetOf (R α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  Target R α β (fun i => Fintype.card β - a i)

def reduceBlock (φ : R →+* A) (p : Block R α β a) : Block A α β a :=
  (p.1.map φ, fun i => φ ∘ p.2 i)

variable [Fintype α] (F : TargetOf R α β a)

/-- The residual is zero precisely when the marked vectors lie on the graph. -/
def residual (p : Block R α β a) (j : ι × β) : R :=
  (p.1 *ᵥ F.2.1 j.1 + (F.2.2.2 j.1 - p.1 * F.2.2.1 j.1) *ᵥ p.2 j.1 - F.1 j.1) j.2

theorem residual_zero (p : Block R α β a) :
    residual F p = 0 ↔ Incident p.1 p.2 F := by
  rw [incident_iff]
  constructor
  · intro h i
    exact (sub_eq_zero.mp (funext fun b => congrFun h (i,b))).symm
  · intro h
    funext ⟨i,b⟩
    exact congrFun (sub_eq_zero.mpr (h i).symm) b

theorem residual_map (φ : R →+* A) (p : Block R α β a) :
    φ ∘ residual F p = residual (a := a) (targetMap φ F) (reduceBlock φ p) := by
  funext ⟨i,b⟩
  simp only [Function.comp_apply,residual,Pi.sub_apply,Pi.add_apply,map_add,map_sub,
    φ.map_mulVec,Matrix.map_sub φ (map_sub φ),Matrix.map_mul]
  rfl

variable [DecidableEq ι] [DecidableEq β] (e : (ι × β) ≃ Out α β ι a)

/-- Mixed matrix giving the difference on a secant. -/
def chord (p q : Block R α β a) : Matrix (ι × β) (ι × β) R :=
  raw e (fun i => F.2.1 i - F.2.2.1 i *ᵥ p.2 i) (fun i => F.2.2.2 i - q.1 * F.2.2.1 i)

theorem chord_map (φ : R →+* A) (p q : Block R α β a) :
    (chord F e p q).map φ = chord (targetMap φ F) e (reduceBlock φ p) (reduceBlock φ q) := by
  ext ⟨i,b⟩ j
  simp only [chord, raw, map_apply, of_apply]
  rcases e j with ⟨t,r⟩ | ⟨l,h⟩
  · by_cases h : b = r
    · simp only [h, ite_true, Pi.sub_apply, map_sub, φ.map_mulVec]
      rfl
    · simp [h]
  · by_cases h' : i = l
    · simp only [h', ite_true]
      change ((F.2.2.2 l - q.1 * F.2.2.1 l).map φ) b h = _
      rw [Matrix.map_sub φ (map_sub φ),Matrix.map_mul]
      rfl
    · simp [h']

theorem chord_forget (z : Source R α β (fun i => Fintype.card β - a i)) :
    chord (forget z) e z.1 z.1 = raw e z.2.1 z.2.2.2 := by
  simp only [chord, forget, w0, add_sub_cancel_right, add_sub_cancel_left]

variable [Fintype ι]

theorem residual_sub (p q : Block R α β a) :
    residual F p - residual F q = chord F e p q *ᵥ pack e (p - q) := by
  funext ⟨i,b⟩
  rw [chord,raw_apply]
  rw [Pi.sub_apply, residual, residual]
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, sub_mulVec, mulVec_sub, mulVec_mulVec,
    Matrix.sub_mul]
  abel

end Schubert.Witness
