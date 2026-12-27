module

public import ThreeGlobal.ExchangeBridgePackets
public import ThreeGlobal.ExchangeDistance
public import ThreeGlobal.ExchangeOrbit

/-!
# Galois action on packets and naturality of the two canonical cuts

Work over a common algebraically closed overfield. All automorphisms
used in the action fix every original arrow entry.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Frame Equiv

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}


def fixing (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ t, σ (entries ar t) = entries ar t}
  one_mem' _ := rfl
  mul_mem' := by
    intro σ τ h g t
    change σ (τ (entries ar t)) = _
    rw [g t, h t]
  inv_mem' := by
    intro σ h t
    exact σ.symm_apply_eq.mpr (h t).symm

def move (g : fixing K ar) : Packet ι n L ≃o Packet ι n L where
  toFun H v := conjugatePlane g.val (H v)
  invFun H v := conjugatePlane g.val⁻¹ (H v)
  left_inv H := funext fun v => by
    dsimp only
    rw [← conjugatePlane_mul, inv_mul_cancel, conjugatePlane_one]
  right_inv H := funext fun v => by
    dsimp only
    rw [← conjugatePlane_mul, mul_inv_cancel, conjugatePlane_one]
  map_rel_iff' := by
    intro A B
    change (fun v => conjugatePlane g.val (A v)) ≤ (fun v => conjugatePlane g.val (B v)) ↔ A ≤ B
    constructor
    · intro h v x hx
      have hh : g.val ∘ x ∈ conjugatePlane g.val (A v) := by
        rw [mem_conjugatePlane]
        simpa using hx
      have h' : g.val ∘ x ∈ conjugatePlane g.val (B v) := h v hh
      rw [mem_conjugatePlane] at h'
      simpa using h'
    · intro h v
      exact Submodule.map_mono (h v)

@[simp] theorem move_one (H : Packet ι n L) : move (1 : fixing K ar) H = H :=
  funext fun v => conjugatePlane_one K (H v)

theorem move_mul (g d : fixing K ar) (H : Packet ι n L) :
    move (g*d) H = move g (move d H) :=
  funext fun v => conjugatePlane_mul g.val d.val (H v)

@[simp] theorem move_back (g : fixing K ar) (H : Packet ι n L) :
    move g⁻¹ (move g H) = H := by rw [← move_mul,inv_mul_cancel,move_one]

@[simp] theorem back_move (g : fixing K ar) (H : Packet ι n L) :
    move g (move g⁻¹ H) = H := by rw [← move_mul,mul_inv_cancel,move_one]

@[simp] theorem rk_move (g : fixing K ar) (H : Packet ι n L) :
    rk (move g H) = rk H := rk_conjugate g.val H

theorem keep_move (g : fixing K ar) (h : preserved ar H) :
    preserved ar (move g H) := preserved_conjugate g.val g.property h

@[simp] theorem shift_move (g : fixing K ar) (H P : Packet ι n L) :
    shift (move g H) (move g P) = shift H P := by
  rw [shift, ← map_inf, rk_move, rk_move, shift]

abbrev Fiber (ar : ι → Arrows n L) (r : VectorZ ι n) :=
  {H : Packet ι n L // preserved ar H ∧ rk H = r}

def action (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r : VectorZ ι n) : fixing K ar →* Perm (Fiber ar r) where
  toFun g :=
    { toFun H := ⟨move g H.val,keep_move g H.property.1,(rk_move _ _).trans H.property.2⟩
      invFun H := ⟨move g⁻¹ H.val,keep_move g⁻¹ H.property.1,(rk_move _ _).trans H.property.2⟩
      left_inv H := Subtype.ext (move_back g H.val)
      right_inv H := Subtype.ext (back_move g H.val) }
  map_one' := Equiv.ext fun H => Subtype.ext (move_one H.val)
  map_mul' g d := Equiv.ext fun H => Subtype.ext (move_mul g d H.val)

theorem action_val (g : fixing K ar) (X : Fiber ar r) :
    (action K ar r g X).val = move g X.val := rfl

variable [Fintype ι]

theorem Fiber.balanced (X : Fiber ar r) (he : euler r (dims ι n - r) = 0) :
    Balanced ar X.val := ⟨X.property.1, by rw [X.property.2, he]⟩

theorem Cuts.transport (f : Cuts ar H a c U R) (g : fixing K ar) :
    Cuts ar (move g H) a c (move g U) (move g R) := by
  refine ⟨⟨keep_move g f.low.keep, (move g).monotone f.low.le, by rw [rk_move, f.low.zero],
    ?_, ?_⟩, ?_⟩
  · intro I hk h
    have l := (move g⁻¹).monotone h
    rw [move_back] at l
    simpa only [rk_move] using f.low.bound _ (keep_move g⁻¹ hk) l
  · intro I hk h e
    have l := (move g⁻¹).monotone h
    rw [move_back] at l
    have h1 := f.low.greatest _ (keep_move g⁻¹ hk) l (by rw [rk_move,e])
    simpa only [back_move] using (move g).monotone h1
  rw [rk_move]
  refine ⟨keep_move g f.high.keep, (move g).monotone f.high.le, by rw [rk_move, f.high.zero],
    ?_,?_⟩
  · intro I hk h
    have l := (move g⁻¹).monotone h
    rw [move_back] at l
    simpa only [rk_move] using f.high.bound _ (keep_move g⁻¹ hk) l
  · intro I hk h e
    have l := (move g⁻¹).monotone h
    rw [move_back] at l
    have h1 := f.high.least _ (keep_move g⁻¹ hk) l (by rw [rk_move,e])
    simpa only [back_move] using (move g).monotone h1

theorem Change.transport (f : Change ar H a c T) (g : fixing K ar) :
    Change ar (move g H) a c (move g T) := by
  refine ⟨keep_move g f.keep, ?_⟩
  rw [← map_inf,← map_sup]
  exact f.cuts.transport g

variable [CharZero K] [IsAlgClosed L]

theorem transitive (hi : AlgebraicIndependent K (entries ar))
    (he : euler r (dims ι n - r) = 0) (X Y : Fiber ar r) :
    ∃ g : fixing K ar, action K ar r g X = Y := by
  obtain ⟨σ,hσ,h⟩ := packet_transitive hi he X.property.1 Y.property.1 X.property.2 Y.property.2
  exact ⟨⟨σ,hσ⟩,Subtype.ext (funext h)⟩

end ThreePlane.Exchange
