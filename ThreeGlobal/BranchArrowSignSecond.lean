module

public import ThreeGlobal.BranchArrowSignKernel

/-!
# Excluding second-order lifts moving only one packet
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt

variable {I J U : Type}

def cross (A : Matrix I J (Mixed E)) : Matrix I J E := A.map (snd ∘ snd)

theorem cross_mul [Fintype J] (A : Matrix I J (Mixed E)) (B : Matrix J U (Mixed E))
    (x : Matrix I J (Dual E)) (y : Matrix J U (Dual E))
    (ha : A.map (side K E) = x) (hb : B.map (side K E) = y)
    (ka : A.map (other K E) = x) (kb : B.map (other K E) = y) :
    cross (A*B) = x.map fst * cross B + x.map snd * y.map snd +
      (x.map snd * y.map snd + cross A * y.map fst) := by
  have ea : (A.map snd).map fst = x.map snd := congrArg (fun M => Matrix.map M snd) ka
  have eb : (B.map snd).map fst = y.map snd := congrArg (fun M => Matrix.map M snd) kb
  change A.map fst = x at ha
  change B.map fst = y at hb
  change ((A*B).map snd).map snd = _
  rw [change_mul, ha, hb, Matrix.map_add snd snd_add, change_mul, change_mul,
    ea, eb]
  rfl

end Branch

namespace PacketChart

open Branch TrivSqZeroExt

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}
    {r : VectorZ ι n} (g : PacketChart K r)
    {u : Pairs g.diagram E} {p : Pairs g.diagram (Dual E)}
    {w : Pairs g.diagram (Mixed E)} {ar : ι → Arrows n E}

def bending (w : Pairs g.diagram (Mixed E)) : Motions ι n E :=
  fun b => cross (g.arrowsAt w b)

theorem bend_formula
    (hp : p.map (base K E).toRingHom = u)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (h : w.map (side K E).toRingHom = p) (k : w.map (other K E).toRingHom = p)
    (hr : g.rise p = 0) (l : Bool) (b) :
    let Y := fun v => cross (g.projectAt w l v)
    let P := g.projectAt u l
    let V := g.moves p l
    let M := matrixOf ar b
    let N := g.bending w b
    let s := armSource b
    let t := armTarget b
    P t * (M * Y s + N * P s) + V t * (M * V s) +
      (V t * (M * V s) + Y t * (M * P s)) = M * Y s + N * P s := by
  have e (f : Mixed E →ₐ[K] Dual E) (hf : w.map f.toRingHom = p) :
      (g.arrowsAt w b).map f = g.arrowsAt p b := by rw [← g.arrows_map,hf]
  have d (f : Mixed E →ₐ[K] Dual E) (hf : w.map f.toRingHom = p) (v) :
      (g.projectAt w l v).map f = g.projectAt p l v := by rw [← g.project_map,hf]
  have t := congrArg cross (g.project_preserves w l b)
  have a : (g.arrowsAt p b).map fst = matrixOf ar b :=
    (g.arrows_map p (base K E) b).symm.trans (hp.symm ▸ ha b)
  have z : (g.arrowsAt p b).map snd = 0 := congrFun hr b
  have m : (g.arrowsAt p b * g.projectAt p l (armSource b)).map fst =
      (g.arrowsAt p b).map fst * (g.projectAt p l (armSource b)).map fst :=
    show (g.arrowsAt p b * g.projectAt p l (armSource b)).map (base K E) = _ from Matrix.map_mul
  have r (f : Mixed E →ₐ[K] Dual E) (hf : w.map f.toRingHom = p) :
      (g.arrowsAt w b * g.projectAt w l (armSource b)).map f =
      g.arrowsAt p b * g.projectAt p l (armSource b) := by
    rw [Matrix.map_mul,e f hf,d f hf]
  rw [cross_mul _ _ _ _ (d _ h _) (r _ h) (d _ k _) (r _ k),
    cross_mul _ _ _ _ (e _ h) (d _ h _) (e _ k) (d _ k _),
    change_mul,m,a,z,g.project_base hp,g.project_base hp,
    Matrix.zero_mul,Matrix.zero_mul,add_zero,zero_add,add_zero] at t
  exact t

theorem bend_attained
    (hp : p.map (base K E).toRingHom = u)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (h : w.map (side K E).toRingHom = p) (k : w.map (other K E).toRingHom = p)
    (hr : g.rise p = 0) (l : Bool) :
    g.bending w + (2:E) •
      (fun b => g.moves p l (armTarget b) * deltaAt ar (g.moves p l) b) ∈
      attained ar (g.packetAt u l) := by
  let Y := fun v => cross (g.projectAt w l v)
  let P := g.projectAt u l
  let V := g.moves p l
  refine (mem_attained _).mpr ⟨Y, ?_⟩
  intro b x hx
  let M := matrixOf ar b
  let N := g.bending w b
  let s := armSource b
  let t := armTarget b
  have z : V t * V t = 0 := by
    calc
      V t * V t = V t * P t * V t := by rw [show V t * P t = V t from (g.move_support hp l t).1]
      _ = 0 := by rw [Matrix.mul_assoc, show P t * V t = 0 from (g.move_support hp l t).2,
        Matrix.mul_zero]
  have e : P t * (M * Y s + N * P s) + V t * (M * V s) +
      (V t * (M * V s) + Y t * (M * P s)) = M * Y s + N * P s :=
    g.bend_formula hp ha h k hr l b
  have a := congrArg (fun A => A *ᵥ x) e
  have f : P s *ᵥ x = x := g.proj_identity _ _ _ _ hx
  simp only [Matrix.add_mulVec, ← mulVec_mulVec, f] at a
  change (N + (2:E) • (V t * (V t * M - M * V s)) - (Y t * M - M * Y s)) *ᵥ x ∈ _
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, z, Matrix.zero_mul, two_smul]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← mulVec_mulVec, Matrix.zero_mulVec]
  have eq : P t *ᵥ (M *ᵥ (Y s *ᵥ x) + N *ᵥ x) =
      (M *ᵥ (Y s *ᵥ x) + N *ᵥ x) -
        (V t *ᵥ (M *ᵥ (V s *ᵥ x)) + Y t *ᵥ (M *ᵥ x)) - V t *ᵥ (M *ᵥ (V s *ᵥ x)) :=
    eq_sub_of_add_eq (eq_sub_of_add_eq a)
  convert g.proj_range u l t (M *ᵥ (Y s *ᵥ x) + N *ᵥ x) using 1
  change _ = P t *ᵥ _
  rw [eq]
  abel

theorem no_bending [CharZero K] [Fintype ι]
    (ht : (entryIdeal K (entries ar)).height = 1)
    (hp : p.map (base K E).toRingHom = u)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (bal : ∀ l, Balanced ar (g.packetAt u l))
    (crit : ∀ l, attained ar (g.packetAt u l) ≠ ⊤)
    (fold : Fold ar (g.packetAt u true))
    (hr : g.rise p = 0) (h0 : g.moves p false = 0) (h1 : g.moves p true ≠ 0)
    (h : w.map (side K E).toRingHom = p) (k : w.map (other K E).toRingHom = p) :
    False := by
  have a := g.bend_attained hp ha h k hr false
  have f : (fun b => g.moves p false (armTarget b) * deltaAt ar (g.moves p false) b) =
      (0 : Motions ι n E) := by
    funext b
    rw [h0, Pi.zero_apply, Pi.zero_apply,Matrix.zero_mul]
  rw [f,smul_zero,add_zero] at a
  have b := common_image ht (bal false).keep (bal true).keep (crit false) a
  have m := Submodule.sub_mem _ (g.bend_attained hp ha h k hr true) b
  rw [add_sub_cancel_left] at m
  have : CharZero E := Algebra.charZero_of_charZero K E
  have t := g.moves_tangent hp true ha (by rw [hr]; exact fun _ => Submodule.zero_mem _)
  apply obstruction_tangent ht (bal true) fold t (mt (g.move_zero_iff hp true).mpr h1)
  simpa only [inv_smul_smul₀ (by norm_num : (2:E) ≠ 0)] using
    Submodule.smul_mem _ (2:E)⁻¹ m

theorem one_constant {L R : Type} [Field L] [CommRing R] [Algebra K L] [Algebra K R]
    [CharZero K] [Fintype ι]
    (ht : (entryIdeal K (entries ar)).height = 1)
    (v : Pairs g.diagram R) (φ : R →ₐ[K] Dual E)
    [IsLocalHom ((base K E).comp φ)] (f t : R →ₐ[K] L)
    (joint : ∀ x y, f x = f y → t x = t y → x = y)
    (hv : v.map φ.toRingHom = p)
    (hp : p.map (base K E).toRingHom = u)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (bal : ∀ l, Balanced ar (g.packetAt u l))
    (crit : ∀ l, attained ar (g.packetAt u l) ≠ ⊤)
    (fold : ∀ l, Fold ar (g.packetAt u l))
    (hz : u.normal.zEntry = 0)
    (hr : g.rise p = 0) (h0 : g.moves p false = 0) (h1 : g.moves p true ≠ 0) :
    f ∘ v.normal.zEntry = 0 ∨ t ∘ v.normal.zEntry = 0 := by
  by_contra! bad
  subst p u
  have hz' := hz
  rw [normal_z_map] at hz'
  obtain ⟨w,h,k⟩ := pair_secant v φ f t joint bad.1 bad.2 hz'
    (g.residual_line ht rfl ha bal crit (fold false) hz hr h0 h1)
  exact g.no_bending ht rfl ha bal crit (fold true) hr h0 h1 h k

end PacketChart

end ThreePlane.Exchange
