module

public import ThreeGlobal.BranchArrowSignJet

/-!
# The two projectors and common arrows on a pair chart
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace PacketChart
open Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt
variable {r : VectorZ ι n} (g : PacketChart K r)

abbrev diagram : Diagram where
  V := ArmVertex ι n
  A := ArmArrow ι n
  vertex := fun v => (g.gauge v).vertex
  s := armSource
  t := armTarget

def point (p : Pairs g.diagram R) (left : Bool) : g.Graphs R :=
  fun v => if left then (p.graph v).X else (p.graph v).X + (p.graph v).Y

def arrowsAt (p : Pairs g.diagram R) (b : ArmArrow ι n) :=
  (g.gauge (armSource b)).unarrow (g.gauge (armTarget b)) (p.arrow b)

def projectAt (p : Pairs g.diagram R) (l : Bool) := g.splitProj (g.point p l)

theorem arrows_map (p : Pairs g.diagram R) {A : Type} [CommRing A] [Algebra K A]
    (f : R →ₐ[K] A) (b) :
    g.arrowsAt (p.map f.toRingHom) b = (g.arrowsAt p b).map f :=
  Gauge.unarrow_map _ _ _ f

theorem project_map (p : Pairs g.diagram R) (l : Bool) {A : Type} [CommRing A] [Algebra K A]
    (f : R →ₐ[K] A) (v) :
    g.projectAt (p.map f.toRingHom) l v = (g.projectAt p l v).map f := by
  rw [projectAt,projectAt]
  have e : g.point (p.map f.toRingHom) l = fun v => (g.point p l v).map f := by
    funext u
    cases l
    · exact (Matrix.map_add _ (map_add f) _ _).symm
    rfl
  rw [e]
  let U := g.point p l
  have he : graphColumns ((U v).map f) = (graphColumns (U v)).map f := by
    ext i k
    cases i with
    | inl i => simp [graphColumns, Matrix.one_apply, apply_ite f]
    | inr i => rfl
  have hh : (fromCols (1 : Matrix (g.Dom v) (g.Dom v) R)
      (0 : Matrix (g.Dom v) (g.Cod v) R)).map f = fromCols 1 0 := by
    ext i k
    cases k <;> simp [Matrix.one_apply,apply_ite f]
  rw [splitProj,splitProj,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    Gauge.ofChart_map,Gauge.toChart_map,hh,he]

theorem project_preserves (p : Pairs g.diagram R) (l : Bool) (b) :
    g.projectAt p l (armTarget b) * (g.arrowsAt p b * g.projectAt p l (armSource b)) =
      g.arrowsAt p b * g.projectAt p l (armSource b) := by
  let U := g.point p l
  have h : Carries (g.arrowsAt p b)
      ((g.gauge (armSource b)).plane (U (armSource b)))
      ((g.gauge (armTarget b)).plane (U (armTarget b))) := by
    rw [Gauge.carries_iff, arrowsAt, Gauge.arrow_unarrow]
    cases l
    · exact (p.preserves b).2
    exact (p.preserves b).1
  have fix (v) (x) (hx : x ∈ (g.gauge v).plane (U v)) : g.splitProj U v *ᵥ x = x := by
    obtain ⟨z,rfl⟩ := hx
    rw [mulVecLin_apply,mulVec_mulVec,splitProj,Matrix.mul_assoc,
      Matrix.mul_assoc _ ((g.gauge v).toChart R),
      ← Matrix.mul_assoc ((g.gauge v).toChart R),Gauge.to_of,Matrix.one_mul,
      graphColumns_split,Matrix.mul_one]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec]
  apply fix
  apply h
  rw [projectAt,splitProj, ← mulVec_mulVec]
  exact ⟨_,rfl⟩

def packetAt (p : Pairs g.diagram E) (l : Bool) := g.packet (g.point p l)

def moves (p : Pairs g.diagram (Dual E)) (l : Bool) : Changes ι n E :=
  fun v => (g.projectAt p l v).map snd

def rise (p : Pairs g.diagram (Dual E)) : Motions ι n E :=
  fun b => (g.arrowsAt p b).map snd

theorem project_base {p : Pairs g.diagram (Dual E)} {u : Pairs g.diagram E}
    (e : p.map (base K E).toRingHom = u) (l : Bool) (v) :
    (g.projectAt p l v).map fst = g.projectAt u l v := by
  rw [← e,g.project_map]
  rfl

theorem proj_range (u : Pairs g.diagram E) (l : Bool) (v) (x) :
    g.projectAt u l v *ᵥ x ∈ g.packetAt u l v := proj_mem _ _ _

theorem proj_identity (u : Pairs g.diagram E) (l : Bool) (v) (x)
    (hx : x ∈ g.packetAt u l v) : g.projectAt u l v *ᵥ x = x := proj_fix _ _ _ hx

theorem move_support {p : Pairs g.diagram (Dual E)} {u : Pairs g.diagram E}
    (_e : p.map (base K E).toRingHom = u) (l : Bool) (v) :
    g.moves p l v * g.projectAt u l v = g.moves p l v ∧
    g.projectAt u l v * g.moves p l v = 0 := by
  let i := inlAlgHom K E E
  let q := u.map i.toRingHom
  have z : (g.projectAt q l v).map snd = 0 := by
    rw [show q = _ from rfl, g.project_map]
    rfl
  have a : q.map (base K E).toRingHom = u := by
    rw [show q = _ from rfl, ← Pairs.map_comp]
    exact u.map_id
  have aux (p q : Pairs g.diagram (Dual E)) :
      (g.projectAt p l v * g.projectAt q l v).map snd =
      (g.projectAt p l v).map snd := congrArg (fun M => Matrix.map M snd)
    (proj_absorb (g.point p l) (g.point q l) v)
  have h := aux p q
  have k := aux q p
  rw [change_mul, g.project_base a, z, Matrix.mul_zero, zero_add] at h
  rw [change_mul, g.project_base a, z, Matrix.zero_mul, add_zero] at k
  exact ⟨h,k⟩

theorem move_motion {p : Pairs g.diagram (Dual E)} {u : Pairs g.diagram E}
    (e : p.map (base K E).toRingHom = u) (l : Bool)
    {ar : ι → Arrows n E} (ha : ∀ b, g.arrowsAt u b = matrixOf ar b) (b) :
    g.rise p b - deltaAt ar (g.moves p l) b ∈
    stable (g.packetAt u l (armSource b)) (g.packetAt u l (armTarget b)) := by
  have h := congrArg (fun M => Matrix.map M snd) (g.project_preserves p l b)
  have eq : (g.arrowsAt p b).map fst = matrixOf ar b :=
    (g.arrows_map p (base K E) b).symm.trans (e.symm ▸ ha b)
  have mul {J I B : Type} [Fintype J] (M : Matrix I J (Dual E)) (N : Matrix J B (Dual E)) :
      (M*N).map fst = M.map fst * N.map fst :=
    show (M*N).map (base K E) = _ from Matrix.map_mul
  rw [change_mul,mul,change_mul,eq,g.project_base e,g.project_base e] at h
  intro x hx
  let V := matrixOf ar b * (g.projectAt p l (armSource b)).map snd +
    (g.arrowsAt p b).map snd * g.projectAt u l (armSource b)
  have hv := congrArg (fun M => M *ᵥ x) h
  rw [Matrix.add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    g.proj_identity u l _ _ hx] at hv
  simp only [rise, deltaAt, moves, Matrix.sub_mulVec, ← mulVec_mulVec]
  have v : V *ᵥ x = matrixOf ar b *ᵥ ((g.projectAt p l (armSource b)).map snd *ᵥ x) +
      (g.arrowsAt p b).map snd *ᵥ x := by
    rw [show V = _ from rfl, Matrix.add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      g.proj_identity u l _ _ hx]
  change _ + _ = V *ᵥ x at hv
  rw [v] at hv
  convert g.proj_range u l (armTarget b) (V *ᵥ x) using 1
  rw [v, eq_sub_of_add_eq hv]
  abel

end PacketChart

end ThreePlane.Exchange
