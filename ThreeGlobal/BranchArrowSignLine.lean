module

public import ThreeGlobal.BranchArrowSignProject

/-!
# Comparing tangent velocities and their quadratic obstructions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt

variable [CharZero K] [Fintype ι] {ar : ι → Arrows n E} {H : Packet ι n E}
  {X Y : Changes ι n E}

theorem scalar_tangent (ht : (entryIdeal K (entries ar)).height = 1) (h : Balanced ar H)
    (tx : X ∈ tangents ar H) (nx : X ∉ linearSystem H H) (ty : Y ∈ tangents ar H) :
    ∃ c : E, Y - c • X ∈ linearSystem H H := by
  let B := linearSystem H H ⊔ Submodule.span E {X}
  have le : B ≤ tangents ar H := sup_le
    (fun U hu b _ => preserves_change h.keep h.keep U (fun v => hu v (Set.mem_univ _)) b)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr tx))
  have lt : linearSystem H H < B := lt_of_le_of_ne le_sup_left (by
    intro h
    apply nx
    rw [h]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := tangent_bound ht h
  have m : Y ∈ B := (Submodule.eq_of_le_of_finrank_le le (by omega)).symm ▸ ty
  obtain ⟨Z,hZ,T,hT,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hT
  exact ⟨c,by rwa [add_sub_cancel_right]⟩

def Fold (ar : ι → Arrows n E) (H : Packet ι n E) : Prop :=
  ∃ X : Changes ι n E,
    (∀ b, deltaAt ar X b ∈ stable (H (armSource b)) (H (armTarget b))) ∧
    (fun b => X (armTarget b) * deltaAt ar X b) ∉ attained ar H

theorem obstruction_tangent (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar H) (hf : Fold ar H)
    (tx : X ∈ tangents ar H) (nx : X ∉ linearSystem H H) :
    (fun b => X (armTarget b) * deltaAt ar X b) ∉ attained ar H := by
  obtain ⟨Y,ty,obs⟩ := hf
  obtain ⟨c, hc⟩ := scalar_tangent ht h tx nx (show Y ∈ tangents ar H from fun b _ => ty b)
  let U := Y - c • X
  let A := c • X
  have t (b) : deltaAt ar A b ∈ stable (H (armSource b)) (H (armTarget b)) :=
    ((tangents ar H).smul_mem c tx) b (Set.mem_univ _)
  let B : Changes ι n E := fun v => A v * U v
  have e (b) : Y (armTarget b) * deltaAt ar Y b -
      (c*c) • (X (armTarget b) * deltaAt ar X b) - deltaAt ar B b =
      U (armTarget b) * deltaAt ar Y b - deltaAt ar A b * U (armSource b) := by
    have eq : (c*c) • (X (armTarget b) * deltaAt ar X b) = A (armTarget b) * deltaAt ar A b := by
      change _ = (c • X (armTarget b)) * (delta ar (c • X)) b
      rw [map_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rfl
    rw [eq]
    simp only [deltaAt, B, show U = Y-A from rfl, Pi.sub_apply, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  intro ht'
  apply obs
  apply (Submodule.sub_mem_iff_left _ ((attained ar H).smul_mem (c*c) ht')).mp
  refine (mem_attained _).mpr ⟨B, fun b => ?_⟩
  rw [Pi.sub_apply, Pi.smul_apply, e]
  intro x hx
  rw [Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (H _).sub_mem (hc _ (Set.mem_univ _) _ (ty b x hx))
    (t b _ (hc _ (Set.mem_univ _) x hx))

end Branch

namespace PacketChart
open Branch

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}
    {r : VectorZ ι n} (g : PacketChart K r)
    {u : Pairs g.diagram E} {p q : Pairs g.diagram (Dual E)}
    {ar : ι → Arrows n E}

theorem moves_zero (hp : p.map (base K E).toRingHom = u)
    (hq : q.map (base K E).toRingHom = u) (l : Bool) (c : E)
    (h : g.moves p l - c • g.moves q l ∈ linearSystem (g.packetAt u l) (g.packetAt u l)) :
    g.moves p l = c • g.moves q l := by
  apply sub_eq_zero.mp
  funext v
  let Z := g.moves p l v - c • g.moves q l v
  have e : Z * g.projectAt u l v = Z := by
    rw [show Z = _ from rfl,Matrix.sub_mul,Matrix.smul_mul,
      (g.move_support hp l v).1,(g.move_support hq l v).1]
  have z : g.projectAt u l v * Z = 0 := by
    rw [show Z = _ from rfl,Matrix.mul_sub,Matrix.mul_smul,
      (g.move_support hp l v).2,(g.move_support hq l v).2,smul_zero,sub_self]
  change Z = 0
  apply Matrix.ext_of_mulVec_single
  intro i
  have a : Z *ᵥ Pi.single i 1 ∈ g.packetAt u l v := by
    rw [← e, ← mulVec_mulVec]
    exact h v (Set.mem_univ _) _ (g.proj_range u l v _)
  have f := g.proj_identity u l v _ a
  rw [mulVec_mulVec,z,Matrix.zero_mulVec] at f
  rw [Matrix.zero_mulVec, f]

theorem move_zero_iff (hp : p.map (base K E).toRingHom = u) (l : Bool) :
    g.moves p l = 0 ↔ g.moves p l ∈ linearSystem (g.packetAt u l) (g.packetAt u l) :=
  ⟨fun e => e.symm ▸ Submodule.zero_mem _, fun h => by
    have he := g.moves_zero hp hp l 0 (by rw [zero_smul,sub_zero]; exact h)
    rwa [zero_smul] at he⟩

theorem moves_tangent (hp : p.map (base K E).toRingHom = u) (l : Bool)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (hr : ∀ b, g.rise p b ∈ stable (g.packetAt u l (armSource b)) (g.packetAt u l (armTarget b))) :
    g.moves p l ∈ tangents ar (g.packetAt u l) := by
  intro b _
  have h := Submodule.sub_mem _ (hr b) (g.move_motion hp l ha b)
  rwa [sub_sub_cancel] at h

def fieldJet (D : Derivation K E E) : E →ₐ[K] Dual E where
  toFun x := ⟨x,D x⟩
  map_zero' := TrivSqZeroExt.ext rfl (map_zero D)
  map_one' := TrivSqZeroExt.ext rfl D.map_one_eq_zero
  map_add' x y := TrivSqZeroExt.ext rfl (map_add D x y)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    change D (x*y) = x*D y + D x*y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]
  commutes' c := TrivSqZeroExt.ext rfl (D.map_algebraMap c)

theorem field_base (u : Pairs g.diagram E) (D : Derivation K E E) :
    (u.map (fieldJet D).toRingHom).map (base K E).toRingHom = u := by
  rw [← Pairs.map_comp]
  exact u.map_id

theorem field_rise (u : Pairs g.diagram E) (D : Derivation K E E)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b) :
    g.rise (u.map (fieldJet D).toRingHom) = speed D ar := by
  funext b
  rw [rise,g.arrows_map,ha]
  rfl

theorem field_move (u : Pairs g.diagram E) (D : Derivation K E E) (l : Bool)
    (h : ¬ ∀ v x, x ∈ g.packetAt u l v → D ∘ x ∈ g.packetAt u l v) :
    g.moves (u.map (fieldJet D).toRingHom) l ≠ 0 := by
  intro e
  apply h
  intro v x hx
  have eq := derivative_mulVec D (g.projectAt u l v) x
  have z : (g.projectAt u l v).map D = 0 := by
    have e' := congrFun e v
    rw [moves,g.project_map] at e'
    exact e'
  rw [g.proj_identity _ _ _ _ hx, z, Matrix.zero_mulVec, add_zero] at eq
  rw [eq]
  exact g.proj_range _ _ _ _

end PacketChart

end ThreePlane.Exchange
