module

public import ThreeGlobal.BranchCoreDerivative

import Schubert.PenSimpleGeneric

/-!
# The common interval of the critical hyperplane

Extremize over all preserved packets. Every critical packet lies
between the same endpoints, without any general position assumptions
on a tuple of special points.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {I S : Packet ι n L} {W : Submodule L (Motions ι n L)}


/-- All matrices carrying the first packet into the second, arrow by arrow,
are annihilated by the normal to W. -/
def Inside (W : Submodule L (Motions ι n L)) (I S : Packet ι n L) : Prop :=
  ∀ N : Motions ι n L,
    (∀ b, N b ∈ stable (I (armSource b)) (S (armTarget b))) → N ∈ W

theorem Inside.mono (h : Inside W I S) (l : I ≤ H) (u : P ≤ S) : Inside W H P :=
  fun N hn => h N (fun b x hx => u _ (hn b x (l _ hx)))

theorem Inside.combine (h : Inside W I S) (k : Inside W H P) :
    Inside W (I ⊓ H) (S ⊔ P) := by
  intro M hm
  have dec (b) : M b ∈ stable (I (armSource b)) (S (armTarget b)) ⊔
      stable (H (armSource b)) (P (armTarget b)) := by
    rw [stable_sup]
    exact hm b
  choose U hu V hv eq using fun b => Submodule.mem_sup.mp (dec b)
  exact (show U + V = M from funext eq) ▸ W.add_mem (h U hu) (k V hv)

theorem Inside.self (ar : ι → Arrows n L) (H : Packet ι n L) :
    Inside (attained ar H) H H := by
  intro N hn
  exact (mem_attained _).mpr ⟨0,fun b => by simpa [deltaAt] using hn b⟩

structure Core (ar : ι → Arrows n L) (W : Submodule L (Motions ι n L))
    (I S : Packet ι n L) : Prop where
  left : preserved ar I
  right : preserved ar S
  inside : Inside W I S
  low : ∀ H, preserved ar H → Inside W H ⊥ → I ≤ H
  high : ∀ H, preserved ar H → Inside W ⊤ H → H ≤ S

theorem core_exists [Fintype ι] (ar : ι → Arrows n L) (W : Submodule L (Motions ι n L)) :
    ∃ I S, Core ar W I S := by
  have init : Inside W ⊤ ⊥ := by
    intro N h
    have eq : N = 0 := by
      funext b
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [Pi.zero_apply,zero_mulVec]
      exact h b _ Submodule.mem_top
    exact eq ▸ W.zero_mem
  obtain ⟨I,⟨hi,a⟩,m⟩ := least_of_inf (fun U => preserved ar U ∧ Inside W U ⊥)
    ⟨top_preserved ar,init⟩ (fun U V u v =>
      ⟨u.1.inf v.1,by simpa using u.2.combine v.2⟩)
  obtain ⟨S,⟨hs,b⟩,k⟩ := greatest_of_sup (fun U => preserved ar U ∧ Inside W ⊤ U)
    ⟨bot_preserved ar,init⟩ (fun U V u v =>
      ⟨u.1.sup v.1,by simpa using u.2.combine v.2⟩)
  exact ⟨I,S,hi,hs,by simpa using a.combine b,fun U u h => m U ⟨u,h⟩,fun U u h => k U ⟨u,h⟩⟩

theorem Core.bounds (c : Core ar W I S) (h : preserved ar H) (e : attained ar H = W) :
    I ≤ H ∧ H ≤ S := by
  have u : Inside W H H := e ▸ Inside.self ar H
  exact ⟨c.low H h (u.mono le_rfl bot_le),c.high H h (u.mono le_top le_rfl)⟩

end Branch

end ThreePlane.Exchange
