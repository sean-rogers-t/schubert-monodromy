module

public import ThreeGlobal.BranchIncidenceChange

/-!
# Paths in the incidence of intertwiners of prescribed rank

For fixed morphism the intertwining equations cut out a linear
space. Interpolate there and in the two changes of bases at once.
At the generic point the changes of bases are units as they specialize
to identity matrices. The polynomial path therefore carries a nonzero
morphism generically, and has the desired two endpoints.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.Incidence

open Matrix ThreePlane.Pair ThreePlane.Profile
open Obstruction Block Polynomial

variable {E F ι : Type} [Field E] [Field F] {d m n : ℕ} {h z : ArmVertex ι n → ℕ}

def segment (M N : Matrix (Fin m) (Fin d) E) : Matrix (Fin m) (Fin d) (Polynomial E) :=
  (1 - X : Polynomial E) • M.map C + (X : Polynomial E) • N.map C

theorem segment_zero (M N : Matrix (Fin m) (Fin d) E) :
    (segment M N).map (Polynomial.aeval (R := E) (0 : E)).toRingHom = M := by
  ext a b
  change Polynomial.aeval (R := E) (0 : E) ((1 - X) * C (M a b) + X * C (N a b)) = _
  simp

theorem segment_one (M N : Matrix (Fin m) (Fin d) E) :
    (segment M N).map (Polynomial.aeval (R := E) (1 : E)).toRingHom = N := by
  ext a b
  change Polynomial.aeval (R := E) (1 : E) ((1 - X) * C (M a b) + X * C (N a b)) = _
  simp

theorem segment_unit (j : Polynomial E →+* F) (hj : Function.Injective j)
    (A : Matrix (Fin d) (Fin d) E) : IsUnit ((segment 1 A).map j).det := by
  apply IsUnit.mk0
  have nz : (segment 1 A).det ≠ 0 := by
    intro h
    let t := (Polynomial.aeval (R := E) (0 : E)).toRingHom
    have e := congrArg t h
    rw [t.map_det,RingHom.mapMatrix_apply,segment_zero,Matrix.det_one,map_zero] at e
    exact one_ne_zero e
  rw [← RingHom.mapMatrix_apply,← j.map_det]
  exact (map_ne_zero_iff _ hj).mpr nz

theorem segment_intertwines (j : Polynomial E →+* F)
    {H H' : Family h E} {Z Z' : Family z E} {M : VertexMaps h z E}
    (hm : Intertwines H Z M) (hm' : Intertwines H' Z' M) :
    Intertwines (fun e => (segment (H e) (H' e)).map j)
      (fun e => (segment (Z e) (Z' e)).map j) (fun v => ((M v).map C).map j) := by
  intro e
  rw [← Matrix.map_mul,← Matrix.map_mul,segment,segment,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    ← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul,hm,hm']

theorem changed_intertwiner {A : VertexMaps h h E} {B : VertexMaps z z E}
    (ha : ∀ v, IsUnit (A v).det) (hb : ∀ v, IsUnit (B v).det)
    {H : Family h E} {Z : Family z E} {M : VertexMaps h z E} (ne : M ≠ 0)
    (hm : Intertwines H Z M) :
    ∃ N : VertexMaps h z E, N ≠ 0 ∧ Intertwines (twist A B H) (twist B A Z) N := by
  let N := fun v => B v * M v * (A v)⁻¹
  have eq (v) : B v * M v = N v * A v := by
    rw [show N v = _ from rfl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (ha _),Matrix.mul_one]
  refine ⟨N,?_,twist_intertwines ha eq hm⟩
  intro h
  apply ne
  funext v
  have e := congrArg (fun X => (B v)⁻¹ * X) (eq v)
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (hb _),Matrix.one_mul,h,Pi.zero_apply,
    Matrix.zero_mul,Matrix.mul_zero] at e
  exact e

def path (A : VertexMaps h h E) (B : VertexMaps z z E) (H H' : Family h E) :
    Family h (Polynomial E) :=
  twist (fun v => segment 1 (A v)) (fun v => segment 1 (B v))
    (fun e => segment (H e) (untwist A B H' e))

theorem path_zero (A : VertexMaps h h E) (B : VertexMaps z z E) (H H' : Family h E) :
    (fun e => (path A B H H' e).map (Polynomial.aeval (R := E) (0 : E)).toRingHom) = H := by
  unfold path
  rw [twist_map]
  simp only [segment_zero,twist_id]

theorem path_one {A : VertexMaps h h E} {B : VertexMaps z z E}
    (ha : ∀ v, IsUnit (A v).det) (hb : ∀ v, IsUnit (B v).det) (H H' : Family h E) :
    (fun e => (path A B H H' e).map (Polynomial.aeval (R := E) (1 : E)).toRingHom) = H' := by
  unfold path
  rw [twist_map]
  simp only [segment_one]
  exact twist_untwist ha hb H'

theorem path_intertwiner (j : Polynomial E →+* F) (hj : Function.Injective j)
    {A : VertexMaps h h E} {B : VertexMaps z z E}
    (ha : ∀ v, IsUnit (A v).det) (hb : ∀ v, IsUnit (B v).det)
    {H H' : Family h E} {Z Z' : Family z E} {M N : VertexMaps h z E}
    (eq : ∀ v, B v * M v = N v * A v) (ne : M ≠ 0)
    (hm : Intertwines H Z M) (hn : Intertwines H' Z' N) :
    ∃ Y : VertexMaps h z F, Y ≠ 0 ∧
      Intertwines (fun e => (path A B H H' e).map j) (fun e => (path B A Z Z' e).map j) Y := by
  unfold path
  rw [twist_map,twist_map]
  refine changed_intertwiner (fun _ => segment_unit j hj _) (fun _ => segment_unit j hj _)
    ?_ (segment_intertwines j hm (untwist_intertwines hb ha eq hn))
  intro e
  apply ne
  funext v
  apply Matrix.map_injective (Polynomial.C_injective (R := E))
  apply Matrix.map_injective hj
  change ((M v).map C).map j = ((0 : Matrix _ _ E).map C).map j
  rw [Matrix.map_zero _ (map_zero _),Matrix.map_zero _ (map_zero _)]
  exact congrFun e v

end ThreePlane.Exchange.Branch.Incidence
