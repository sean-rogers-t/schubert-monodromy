module

public import ThreeGlobal.BranchArrowMixed

/-!
# The packet chart over a local ring

Assemble and recover parameters over a commutative ring, to specialize
the same graph chart at both a generic point and its reduction.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile MvPolynomial

variable {K L R ι : Type} [Field K] [Field L] [CommRing R] [Algebra K L] [Algebra K R]
  {n : ℕ} {ar : ι → Arrows n L} {r : VectorZ ι n}

namespace PacketChart

section

variable {i j : Vertex}

def assemble (X : Matrix i.Cod i.Dom R) (Y : Matrix j.Cod j.Dom R)
    (u : Blocks i j R) : Matrix j.Amb i.Amb R :=
  fromBlocks (u.U - u.B * X) u.B (Y * u.U - (u.W + Y * u.B) * X) (u.W + Y * u.B)

private theorem assemble_map (X : Matrix i.Cod i.Dom R) (Y : Matrix j.Cod j.Dom R)
    (u : Blocks i j R) (f : R →ₐ[K] L) :
    (assemble X Y u).map f = glue (X.map f) (Y.map f) (u.map f.toRingHom) := by
  simp only [assemble, glue, fromBlocks_map, Matrix.map_sub _ (map_sub f),
    Matrix.map_add _ (map_add f), Matrix.map_mul]
  rfl

def separate (X : Matrix i.Cod i.Dom R) (Y : Matrix j.Cod j.Dom R)
    (M : Matrix j.Amb i.Amb R) : Blocks i j R where
  B := M.toBlocks₁₂
  U := M.toBlocks₁₁ + M.toBlocks₁₂ * X
  W := M.toBlocks₂₂ - Y * M.toBlocks₁₂

private theorem separate_map (X : Matrix i.Cod i.Dom R) (Y : Matrix j.Cod j.Dom R)
    (M : Matrix j.Amb i.Amb R) (f : R →ₐ[K] L) :
    (separate X Y M).map f.toRingHom = split (X.map f) (Y.map f) (M.map f) := by
  apply Blocks.ext
  · rfl
  · change (M.toBlocks₁₁ + M.toBlocks₁₂ * X).map f = _
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul]
    rfl
  change (M.toBlocks₂₂ - Y * M.toBlocks₁₂).map f = _
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul]
  rfl

end

variable (g : PacketChart K r)

def ringBlocks (x : g.Slot → R) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex R where
  U := Matrix.of fun i j => x (.inr ⟨b, .inl (i, j)⟩)
  W := Matrix.of fun i j => x (.inr ⟨b, .inr (.inl (i, j))⟩)
  B := Matrix.of fun i j => x (.inr ⟨b, .inr (.inr (i, j))⟩)

def ringRecover (x : g.Slot → R) : Entry ι n → R :=
  let V : g.Graphs R := fun v => Matrix.of fun i j => x (.inl ⟨v, i, j⟩)
  fun t => (g.gauge (armSource t.1)).unarrow (g.gauge (armTarget t.1))
    (assemble (V (armSource t.1)) (V (armTarget t.1)) (g.ringBlocks x t.1)) t.2.1 t.2.2

private theorem ringRecover_map (x : g.Slot → R) (f : R →ₐ[K] L) :
    g.recover (f ∘ x) = f ∘ g.ringRecover x := by
  funext t
  let b := t.1
  let V : g.Graphs R := fun v => Matrix.of fun i j => x (.inl ⟨v, i, j⟩)
  let M := assemble (V (armSource b)) (V (armTarget b)) (g.ringBlocks x b)
  change _ = (((g.gauge (armSource b)).unarrow (g.gauge (armTarget b)) M).map f) t.2.1 t.2.2
  unfold M
  rw [← Gauge.unarrow_map, assemble_map]
  rfl

def polyRecover : Entry ι n → MvPolynomial g.Slot K := g.ringRecover X

theorem polyRecover_eval (x : g.Slot → L) :
    aeval x ∘ g.polyRecover = g.recover x := by
  have he := g.ringRecover_map MvPolynomial.X (aeval (R := K) x)
  rw [show aeval (R := K) x ∘ MvPolynomial.X = x from funext (aeval_X x)] at he
  exact he.symm

def ringSplit (U : g.Graphs R) (x : Entry ι n → R) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex R :=
  separate (U (armSource b)) (U (armTarget b))
    ((g.gauge (armSource b)).arrow (g.gauge (armTarget b))
      (Matrix.of fun i j => x ⟨b, i, j⟩))

def ringParameters (U : g.Graphs R) (x : Entry ι n → R) : g.Slot → R
  | .inl ⟨v, i, j⟩ => U v i j
  | .inr ⟨b, .inl (i, j)⟩ => (g.ringSplit U x b).U i j
  | .inr ⟨b, .inr (.inl (i, j))⟩ => (g.ringSplit U x b).W i j
  | .inr ⟨b, .inr (.inr (i, j))⟩ => (g.ringSplit U x b).B i j

theorem ringParameters_map (U : g.Graphs R) (x : Entry ι n → R) (f : R →ₐ[K] L)
    (he : f ∘ x = entries ar) :
    f ∘ g.ringParameters U x = g.parameters (fun v => (U v).map f) ar := by
  have h (b) : (g.ringSplit U x b).map f.toRingHom =
      g.blocks (fun v => (U v).map f) ar b := by
    rw [ringSplit, separate_map, ← Gauge.arrow_map]
    have hm : (Matrix.of fun i j => x ⟨b, i, j⟩).map f = matrixOf ar b :=
      Matrix.ext fun i j => congrFun he ⟨b, i, j⟩
    rw [hm]
    rfl
  funext t
  rcases t with _ | ⟨b, ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩⟩
  · rfl
  · exact congrArg (fun u => u.U i j) (h b)
  · exact congrArg (fun u => u.W i j) (h b)
  exact congrArg (fun u => u.B i j) (h b)

end PacketChart

end ThreePlane.Exchange
