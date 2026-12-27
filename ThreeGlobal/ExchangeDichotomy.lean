module

public import ThreeGlobal.ExchangeReduction

/-!
# The collapse or bijection dichotomy

The reduction on a minimum displacement either contracts each clique
to one point, or is an equivariant bijection preserving and reflecting
nearest edges. This holds without primitivity or connectedness.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable [Fintype ι] {b d t : VectorZ ι n}


def Contracts (b : VectorZ ι n) (f : Fiber ar r → Fiber ar t) : Prop :=
  ∀ X Y, f X = f Y ↔ X = Y ∨ Edge b X Y

structure Reindex (b d : VectorZ ι n) (f : Fiber ar r → Fiber ar t) : Prop where
  bijective : Function.Bijective f
  nearest : Minimum ar t d
  iso : Isotropic t d
  edges : ∀ X Y, Edge b X Y ↔ Edge d (f X) (f Y)

variable [CharZero K] [IsAlgClosed L] {f : Fiber ar r → Fiber ar t} {X Y : Fiber ar r}

theorem Reduction.cost (u : Reduction K ar r b t f) (e : Edge b X Y)
    (P Q : Fiber ar r) :
    shift P.val Q.val none ≤ b none - shift (f X).val (f Y).val none +
      shift (f P).val (f Q).val none := (u.edge_facts e).2 P Q none

theorem Reduction.contracts (u : Reduction K ar r b t f) (m : Minimum ar r b)
    (e : Edge b X Y) (zero : shift (f X).val (f Y).val none = 0) : Contracts b f := by
  intro P Q
  constructor
  · intro eq
    by_cases h : P = Q
    · exact .inl h
    have bnd := u.cost e P Q
    rw [zero, (u.target.separate _ _).mpr eq,sub_zero,add_zero] at bnd
    exact .inr (m.center u.source (le_antisymm bnd (m.least _ _ h)))
  · rintro (rfl | hp)
    · rfl
    apply (u.target.separate _ _).mp
    rwa [u.edge_constant e hp]

theorem Reduction.reindex (u : Reduction K ar r b t f) (m : Minimum ar r b)
    (e : Edge b X Y) (pos : 0 < shift (f X).val (f Y).val none) :
    Reindex b (shift (f X).val (f Y).val) f := by
  have low (P Q : Fiber ar r) (ne : P ≠ Q) :
      shift (f X).val (f Y).val none ≤ shift (f P).val (f Q).val none := by
    have := u.cost e P Q
    have := m.least _ _ ne
    omega
  refine ⟨⟨?_,u.onto⟩,⟨pos,⟨f X,f Y,rfl⟩,?_⟩,(u.edge_facts e).1,?_⟩
  · intro P Q eq
    by_contra ne
    have h := low P Q ne
    rw [(u.target.separate _ _).mpr eq] at h
    exact (not_le.mpr pos) h
  · intro U V ne
    obtain ⟨P,rfl⟩ := u.onto U
    obtain ⟨Q,rfl⟩ := u.onto V
    exact low P Q (fun h => ne (congrArg f h))
  · intro P Q
    refine ⟨u.edge_constant e, fun he => ?_⟩
    have l := u.cost e P Q
    have ne : P ≠ Q := by
      rintro rfl
      have h := congrFun (Eq.symm he) none
      rw [shift_self] at h
      exact (ne_of_gt pos) h
    rw [congrFun he none] at l
    exact m.center u.source (le_antisymm (by omega) (m.least _ _ ne))

theorem Reduction.dichotomy (u : Reduction K ar r b t f) (m : Minimum ar r b) :
    Contracts b f ∨ ∃ d, Reindex b d f := by
  obtain ⟨X,Y,e⟩ := m.attains
  rcases (show 0 ≤ shift (f X).val (f Y).val none from shift_nonneg _ _ none).eq_or_lt
    with z | p
  · exact .inl (u.contracts m e z.symm)
  · exact .inr ⟨_, u.reindex m e p⟩

end ThreePlane.Exchange
