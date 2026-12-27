module

public import ThreeGlobal.BranchIncidenceAlign

/-!
# Polynomial changes of bases for the rank incidence

Clear both source determinants on each arrow. This represents the
ordinary change of bases followed by multiplication of both arrows by
the same scalar. It preserves the intertwining equations and makes the
transformation polynomial in both changes of bases.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.Incidence

open Module Matrix ThreePlane.Pair ThreePlane.Profile
open Obstruction Block

variable {E R S ι : Type} [Field E] [CommRing R] [CommRing S]
    {n : ℕ} {h z : ArmVertex ι n → ℕ}

def twist (A : VertexMaps h h R) (B : VertexMaps z z R) (H : Family h R) : Family h R :=
  fun e => (B (armSource e)).det • (A (armTarget e) * H e * (A (armSource e)).adjugate)

def untwist (A : VertexMaps h h E) (B : VertexMaps z z E) (H : Family h E) : Family h E :=
  fun e => ((B (armSource e)).det * (A (armSource e)).det)⁻¹ •
    ((A (armTarget e))⁻¹ * H e * A (armSource e))

theorem twist_map (f : R →+* S) (A : VertexMaps h h R) (B : VertexMaps z z R)
    (H : Family h R) :
    (fun e => (twist A B H e).map f) = twist (fun v => (A v).map f) (fun v => (B v).map f)
      (fun e => (H e).map f) := by
  have smul {m d : ℕ} (r : R) (M : Matrix (Fin m) (Fin d) R) :
      (r • M).map f = f r • M.map f := Matrix.ext fun _ _ => map_mul f _ _
  funext e
  rw [twist,smul,Matrix.map_mul,Matrix.map_mul,f.map_det,twist]
  exact congrArg (fun X => ((B (armSource e)).map f).det •
    ((A (armTarget e)).map f * (H e).map f * X)) (f.map_adjugate _)

theorem twist_id (H : Family h R) :
    twist (fun _ => 1) (z := z) (fun _ => 1) H = H := by
  funext e
  rw [twist,Matrix.adjugate_one,Matrix.det_one,one_smul,Matrix.one_mul,Matrix.mul_one]

theorem twist_untwist {A : VertexMaps h h E} {B : VertexMaps z z E}
    (ha : ∀ v, IsUnit (A v).det) (hb : ∀ v, IsUnit (B v).det) (H : Family h E) :
    twist A B (untwist A B H) = H := by
  funext e
  rw [twist,untwist,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (ha _),Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_adjugate,
    Matrix.mul_smul,Matrix.mul_one,← mul_smul,← mul_smul]
  rw [mul_assoc,mul_left_comm,inv_mul_cancel₀ ((hb _).mul (ha _)).ne_zero,one_smul]

theorem untwist_intertwines {A : VertexMaps h h E} {B : VertexMaps z z E}
    (hb : ∀ v, IsUnit (B v).det) (ha : ∀ v, IsUnit (A v).det)
    {H : Family h E} {Z : Family z E} {M N : VertexMaps h z E}
    (eq : ∀ v, B v * M v = N v * A v) (hn : Intertwines H Z N) :
    Intertwines (untwist A B H) (untwist B A Z) M := by
  have eq' (v) : M v * (A v)⁻¹ = (B v)⁻¹ * N v := by
    have h := congrArg (fun X => (B v)⁻¹ * X * (A v)⁻¹) (eq v)
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (hb _),Matrix.one_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (ha _),Matrix.mul_one] at h
    exact h
  intro e
  rw [untwist,untwist,Matrix.mul_smul,Matrix.smul_mul,mul_comm (B _).det,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,eq',Matrix.mul_assoc _ (N _),hn,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_assoc,eq]

theorem twist_intertwines {A : VertexMaps h h E} {B : VertexMaps z z E}
    (ha : ∀ v, IsUnit (A v).det)
    {H : Family h E} {Z : Family z E} {M N : VertexMaps h z E}
    (eq : ∀ v, B v * M v = N v * A v) (hm : Intertwines H Z M) :
    Intertwines (twist A B H) (twist B A Z) N := by
  intro e
  suffices he : N (armTarget e) * twist A B H e * A (armSource e) =
      twist B A Z e * N (armSource e) * A (armSource e) by
    have h := congrArg (fun X => X * (A (armSource e))⁻¹) he
    rwa [Matrix.mul_assoc,Matrix.mul_assoc (twist _ _ _ _ * _),Matrix.mul_nonsing_inv _ (ha _),
      Matrix.mul_one,Matrix.mul_one] at h
  rw [Matrix.mul_assoc (twist _ _ _ _),← eq,twist,twist,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_assoc (N _),Matrix.mul_assoc (_ * _) _ (A _),
    Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    ← Matrix.mul_assoc (N _),← eq,Matrix.mul_assoc (B _) (M _),hm,
    ← Matrix.mul_assoc (_ * _ * _) (B _),Matrix.mul_assoc (_ * _) _ (B _),
    Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_assoc,
    smul_comm]

end ThreePlane.Exchange.Branch.Incidence
