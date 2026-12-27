module

public import ThreeGlobal.ExchangeThreeRank
import all ThreeGlobal.ExchangeMotion

/-!
# Simultaneous motion of three arbitrary subobjects

The derivative along the first two subspaces is compatible with
their sum and intersection. The four common equations therefore
permit the third velocity to be glued to the first two.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ}
variable {K : Type} [Field K] [Algebra K L]
  {D : Derivation K L L} {X Y : Matrix (Fin n) (Fin n) L}
  {A B : Submodule L (Fin n → L)}

private theorem along_sup (h : Along D X A) (k : Along D X B) : Along D X (A ⊔ B) := by
  intro v hv
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  rw [show D ∘ (u+w) = D ∘ u + D ∘ w by ext; simp,mulVec_add,add_sub_add_comm]
  exact Submodule.add_mem_sup (h _ hu) (k _ hw)

private theorem agree (h : Along D X A) (k : Along D Y B) :
    X-Y ∈ stable (A ⊓ B) (A ⊔ B) := by
  intro v hv
  have e := (A ⊔ B).sub_mem (Submodule.mem_sup_right (k v hv.2))
    (Submodule.mem_sup_left (h v hv.1))
  rw [sub_sub_sub_cancel_left] at e
  rw [sub_mulVec]
  exact e

theorem velocity (D : Derivation K L L) (A B C : Submodule L (Fin n → L)) :
    ∃ X, Along D X A ∧ Along D X B ∧ Along D X C := by
  obtain ⟨X,ha,hb⟩ := pair_velocity D A B
  obtain ⟨Y,hc⟩ := one_velocity D C
  have both : Along D X (A ⊓ B) := fun v hv => ⟨ha v hv.1,hb v hv.2⟩
  have h : X-Y ∈ stable A A ⊓ stable B B ⊔ stable C C := by
    rw [stable_three]
    exact ⟨⟨⟨agree (along_sup ha hb) hc,agree ha hc⟩,agree hb hc⟩,agree both hc⟩
  obtain ⟨P,hp,Q,hq,e⟩ := Submodule.mem_sup.mp h
  refine ⟨X-P,ha.sub hp.1,hb.sub hp.2,?_⟩
  have eq : X-P = Y - -Q := by rw [sub_eq_iff_eq_add.mp e.symm]; abel
  rw [eq]
  exact hc.sub ((stable C C).neg_mem hq)

variable [Fintype ι] [CharZero K] {ar : ι → Arrows n L}
  {H P R : Packet ι n L}

theorem motion (hi : AlgebraicIndependent K (entries ar)) (h : preserved ar H)
    (p : preserved ar P) (r : preserved ar R) (N : Motions ι n L) :
    ∃ X : Changes ι n L, ∀ b, N b - deltaAt ar X b ∈
      combined H P R (armSource b) (armTarget b) := by
  obtain ⟨D,hD⟩ := prescribe hi N
  choose X a b c using fun v => velocity D (H v) (P v) (R v)
  refine ⟨X,fun e => ?_⟩
  rw [hD e,deltaAt]
  exact ⟨⟨arrow_velocity (a _) (a _) (h e),arrow_velocity (b _) (b _) (p e)⟩,
    arrow_velocity (c _) (c _) (r e)⟩

theorem excess_bound (hi : AlgebraicIndependent K (entries ar)) (h : preserved ar H)
    (p : preserved ar P) (r : preserved ar R) : 0 ≤ excess (combined H P R) := by
  apply excess_nonneg _ ar _ (motion hi h p r)
  intro X hx e
  exact ⟨⟨preserves_change h h X (fun v => (hx v).1.1) e,
    preserves_change p p X (fun v => (hx v).1.2) e⟩,
    preserves_change r r X (fun v => (hx v).2) e⟩

end ThreePlane.Exchange.Triple
