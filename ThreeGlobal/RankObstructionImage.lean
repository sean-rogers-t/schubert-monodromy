module

public import ThreeGlobal.RankObstructionBase

/-!
# Endomorphism images preserve perpendicularity on both sides

The composite of the inclusion and the projection is an arbitrary
endomorphism. Only the inclusion and the projection have to respect
arrows. Their one-sided inverses are taken separately at each vertex.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

structure Image (M : Family a L) (P : Family b L) where
  i : VertexMaps b a L
  q : VertexMaps a b L
  l : VertexMaps a b L
  r : VertexMaps b a L
  inc : Intertwines P M i
  proj : Intertwines M P q
  left : ∀ v, l v * i v = 1
  right : ∀ v, q v * r v = 1

variable {M : Family a L} {P : Family b L} {N : Family c L}

def Image.refl (M : Family a L) : Image M M where
  i := 1
  q := 1
  l := 1
  r := 1
  inc := Intertwines.id M
  proj := Intertwines.id M
  left _ := Matrix.one_mul _
  right _ := Matrix.one_mul _

def Image.trans (h : Image M P) (g : Image P N) : Image M N where
  i v := h.i v * g.i v
  q v := g.q v * h.q v
  l v := g.l v * h.l v
  r v := h.r v * g.r v
  inc := h.inc.comp g.inc
  proj := g.proj.comp h.proj
  left v := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h.l v), h.left, Matrix.one_mul, g.left]
  right v := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h.q v), h.right, Matrix.one_mul, g.right]

theorem Image.proj_cancel (h : Image M P) {X : VertexMaps b c L}
    (eq : (fun v => X v * h.q v) = 0) : X = 0 := by
  funext v
  have e : X v * h.q v = 0 := congrFun eq v
  simpa only [Pi.zero_apply, Matrix.mul_assoc, h.right, Matrix.mul_one, Matrix.zero_mul] using
    congrArg (fun A => A * h.r v) e

theorem Image.inc_cancel (h : Image M P) {X : VertexMaps c b L}
    (eq : (fun v => h.i v * X v) = 0) : X = 0 := by
  funext v
  have e : h.i v * X v = 0 := congrFun eq v
  simpa only [Pi.zero_apply, ← Matrix.mul_assoc, h.left, Matrix.one_mul, Matrix.mul_zero] using
    congrArg (fun A => h.l v * A) e

theorem Perp.image_left (e : Perp M N) (h : Image M P) : Perp P N := by
  rw [perp_iff] at e ⊢
  refine ⟨fun X hx => h.proj_cancel (e.1 _ (hx.comp h.proj)), ?_⟩
  intro A
  obtain ⟨X,hX⟩ := e.2 (fun t => A t * h.l (armSource t))
  refine ⟨fun v => X v * h.i v, ?_⟩
  funext t
  have g : X (armTarget t) * M t - N t * X (armSource t) =
      A t * h.l (armSource t) := congrFun hX t
  rw [delta_apply, Matrix.mul_assoc, h.inc t, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.sub_mul, g, Matrix.mul_assoc, h.left, Matrix.mul_one]

theorem Perp.image_right (e : Perp N M) (h : Image M P) : Perp N P := by
  rw [perp_iff] at e ⊢
  refine ⟨fun X hx => h.inc_cancel (e.1 _ (h.inc.comp hx)), ?_⟩
  intro A
  obtain ⟨X,hX⟩ := e.2 (fun t => h.r (armTarget t) * A t)
  refine ⟨fun v => h.q v * X v, ?_⟩
  funext t
  have g : X (armTarget t) * N t - M t * X (armSource t) =
      h.r (armTarget t) * A t := congrFun hX t
  rw [delta_apply, ← Matrix.mul_assoc (P t), ← h.proj t, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_sub, g, ← Matrix.mul_assoc, h.right, Matrix.one_mul]

end ThreePlane.Exchange.Obstruction
