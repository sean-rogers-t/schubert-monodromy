module

public import ThreeGlobal.ExchangeLocalChart
public import ThreeGlobal.ExchangeRank

/-!
# The two-term differential for arbitrary diagonal blocks

The two argument families can have completely different dimensions.
The kernel records morphisms. Bijectivity means that both morphism
and extension spaces vanish.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

abbrev VertexMaps (a b : ArmVertex ι n → ℕ) (L : Type) :=
  ∀ v, Matrix (Fin (b v)) (Fin (a v)) L

abbrev ArrowMaps (a b : ArmVertex ι n → ℕ) (L : Type) :=
  ∀ e, Matrix (Fin (b (armTarget e))) (Fin (a (armSource e))) L

def Live (a : ArmVertex ι n → ℕ) : Prop := ∃ v, 0 < a v

def Intertwines (M : Family a L) (N : Family b L) (X : VertexMaps a b L) : Prop :=
  ∀ e, X (armTarget e) * M e = N e * X (armSource e)

def delta (M : Family a L) (N : Family b L) : VertexMaps a b L →ₗ[L] ArrowMaps a b L where
  toFun X e := X (armTarget e) * M e - N e * X (armSource e)
  map_add' X Y := by
    funext e
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' t X := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

def Perp (M : Family a L) (N : Family b L) : Prop := Function.Bijective (delta M N)

def Schur (M : Family a L) : Prop :=
  ∀ X, Intertwines M M X → ∃ t : L, X = t • (1 : VertexMaps a a L)

def Rigid (M : Family a L) : Prop := Function.Surjective (delta M M)

variable {M : Family a L} {N : Family b L} {P : Family c L}

theorem delta_apply (M : Family a L) (N : Family b L) (X : VertexMaps a b L) (e) :
    delta M N X e = X (armTarget e) * M e - N e * X (armSource e) := rfl

theorem delta_zero {X : VertexMaps a b L} :
    delta M N X = 0 ↔ Intertwines M N X := by
  simp only [funext_iff, delta_apply, Pi.zero_apply, sub_eq_zero, Intertwines]

theorem Intertwines.id (M : Family a L) : Intertwines M M 1 := by
  intro e
  simp

theorem Intertwines.comp {X : VertexMaps a b L} {Y : VertexMaps b c L}
    (h : Intertwines N P Y) (g : Intertwines M N X) :
    Intertwines M P (fun v => Y v * X v) := by
  intro e
  rw [Matrix.mul_assoc, g e, ← Matrix.mul_assoc, h e, Matrix.mul_assoc]

theorem Intertwines.smul {X : VertexMaps a b L} (h : Intertwines M N X) (t : L) :
    Intertwines M N (t • X) := by
  intro e
  simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, h e]

theorem perp_iff :
    Perp M N ↔ (∀ X, Intertwines M N X → X = 0) ∧ Function.Surjective (delta M N) := by
  simp only [Perp, Function.Bijective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot', delta_zero]

theorem Live.one_ne_zero (h : Live a) : (1 : VertexMaps a a L) ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  let i : Fin (a v) := ⟨0,hv⟩
  intro e
  simpa using congrArg (fun X => X v i i) e

theorem Schur.ker (h : Schur M) : LinearMap.ker (delta M M) = L ∙ (1 : VertexMaps a a L) := by
  ext X
  simp only [LinearMap.mem_ker, delta_zero, Submodule.mem_span_singleton]
  exact ⟨fun g => let ⟨t, e⟩ := h X g; ⟨t,e.symm⟩, by
    rintro ⟨t,rfl⟩
    exact (Intertwines.id M).smul t⟩

variable [Fintype ι]

theorem finrank_delta (_M : Family a L) (_N : Family b L) :
    euler (asInt a) (asInt b) =
      (finrank L (VertexMaps a b L) : ℤ) - finrank L (ArrowMaps a b L) := by
  simp only [euler, asInt, VertexMaps, ArrowMaps, finrank_pi_fintype, finrank_matrix,
    Fintype.card_fin, finrank_self, mul_one, Nat.cast_sum, Nat.cast_mul, one_mul, mul_comm]

theorem Perp.euler_eq (h : Perp M N) : euler (asInt a) (asInt b) = 0 := by
  rw [finrank_delta M N, (LinearEquiv.ofBijective _ h).finrank_eq, sub_self]

theorem Schur.finrank_range (h : Schur M) (ha : Live a) :
    finrank L (LinearMap.range (delta M M)) + 1 = finrank L (VertexMaps a a L) := by
  have r := (delta M M).finrank_range_add_finrank_ker
  rwa [h.ker, finrank_span_singleton ha.one_ne_zero] at r

theorem Schur.nonpos (h : Schur M) (ha : Live a) (hr : ¬Rigid M) :
    euler (asInt a) (asInt a) ≤ 0 := by
  have hlt : LinearMap.range (delta M M) < ⊤ :=
    lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hr)
  have l := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_delta M M, ← h.finrank_range ha]
  rw [finrank_top] at l
  omega

end ThreePlane.Exchange.Obstruction
