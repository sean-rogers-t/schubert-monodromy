module

public import ThreeGlobal.ProfileSupport
public import ThreeGlobal.ProfileSpecialization
public import ThreeGlobal.ProfileStable
public import ThreeGlobal.ProfileJacobian
import Schubert.PenSimpleGeneric
import Mathlib.Tactic.Abel

/-!
# A coordinate chart for any prescribed pattern of zero entries

Use the inverse, so the change of bases is an actual group action.
The specialization lemma moves from a single instance to independent
parameters, including when the two instances live over different fields.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Motion

open Matrix ThreePlane.Pair

variable {ι A B K L E : Type} [CommRing A] [CommRing B] [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] {n m : ℕ}

abbrev Bases (ι : Type) (n : ℕ) (A : Type) [CommRing A] :=
  ∀ v : ArmVertex ι n, GeneralLinearGroup (Fin (armDim v)) A

def values (M : Motions ι n A) (t : Entry ι n) : A :=
  M t.1 t.2.1 t.2.2

def mask (p : Entry ι n → Prop) (x : Vars ι n → A) : Motions ι n A := by
  classical
  exact fun b => Matrix.of fun i j => if p ⟨b,i,j⟩ then x (.inr ⟨b,i,j⟩) else 0

def Supported (p : Entry ι n → Prop) (M : Motions ι n A) : Prop :=
  ∀ b i j, M b i j ≠ 0 → p ⟨b,i,j⟩

theorem supported (p : Entry ι n → Prop) (x : Vars ι n → A) :
    Supported p (mask p x) := by
  classical
  intro b i j hij
  by_contra hn
  exact hij (ite_eq_right hn)

def act (g : Bases ι n A) (M : Motions ι n A) : Motions ι n A :=
  fun b => (g (armTarget b)).val * M b * ((g (armSource b))⁻¹).val

theorem act_eq (g : Bases ι n A) (M : Motions ι n A) (b : ArmArrow ι n) :
    act g M b * (g (armSource b)).val = (g (armTarget b)).val * M b := by
  rw [act, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem act_surjective (g : Bases ι n A) : Function.Surjective (act g) := by
  intro Y
  refine ⟨act g⁻¹ Y, ?_⟩
  funext b
  simp only [act, Pi.inv_apply, inv_inv]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private theorem map_act {x : Vars ι n → A} {y : Vars ι n → B} (f : A →+* B)
    (hx : f ∘ x = y) {g : Bases ι n A} {u : Bases ι n B}
    (hg : ∀ v, (g v).val = vertexMatrix x v)
    (hu : ∀ v, (u v).val = vertexMatrix y v) (p : Entry ι n → Prop) :
    f ∘ values (act g (mask p x)) = values (act u (mask p y)) := by
  classical
  subst y
  have hm (b) : (mask p x b).map f = mask p (f ∘ x) b := by
    ext i j
    simp [mask, apply_ite f]
  have he (b) : (act g (mask p x) b).map f = act u (mask p (f ∘ x)) b := by
    have eq := congrArg (fun M => M.map f) (act_eq g (mask p x) b)
    simp only [Matrix.map_mul, hg, hm] at eq
    have e (v) : (vertexMatrix x v).map f = (u v).val := (hu v).symm
    rw [e,e,← act_eq u (mask p (f ∘ x)) b] at eq
    have r := congrArg (fun M => M * ((u (armSource b))⁻¹).val) eq
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at r
    exact r
  funext t
  exact congrArg (fun M => M t.2.1 t.2.2) (he t.1)

/-- Specialize the bases and allowed coefficients together. -/
theorem generic_act {x : Vars ι n → L} (hi : AlgebraicIndependent K x)
    {g : Bases ι n L} (hg : ∀ v, (g v).val = vertexMatrix x v)
    {p : Entry ι n → Prop} {u : Bases ι n E} {M : Motions ι n E}
    (hs : Supported p M) (ha : AlgebraicIndependent K (values (act u M))) :
    AlgebraicIndependent K (values (act g (mask p x))) := by
  classical
  let y : Vars ι n → E := Sum.elim (fun t => (u t.1).val t.2.1 t.2.2) (values M)
  have hy (v) : (u v).val = vertexMatrix y v := rfl
  have hm : mask p y = M := by
    funext b
    ext i j
    change (if p ⟨b,i,j⟩ then M b i j else 0) = _
    split
    · rfl
    next hn => exact (by_contra fun hv => hn (hs b i j hv)).symm
  obtain ⟨R,_,_,f,q,hf,_,z,hx,hz⟩ := specialize hi y
  have hu (v) : IsUnit (vertexMatrix z v) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit q
    change IsUnit (q.toRingHom _)
    rw [RingHom.map_det]
    have ht : q.toRingHom.mapMatrix (vertexMatrix z v) = vertexMatrix y v := by
      rw [← hz]
      rfl
    rw [ht, ← Matrix.isUnit_iff_isUnit_det, ← hy]
    exact (u v).isUnit
  let w : Bases ι n R := fun v => (hu v).unit
  have hw (v) : (w v).val = vertexMatrix z v := (hu v).unit_spec
  have hk : AlgebraicIndependent K (values (act w (mask p z))) := by
    apply AlgebraicIndependent.of_comp q
    change AlgebraicIndependent K (q.toRingHom ∘ _)
    rw [map_act q.toRingHom hz hw hy, hm]
    exact ha
  rw [← map_act f.toRingHom hx hw hg]
  exact hk.map' (f := f) hf

end ThreePlane.Profile.Motion
