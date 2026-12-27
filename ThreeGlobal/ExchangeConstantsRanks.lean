module

public import ThreeGlobal.ExchangeConstantsBase
public import ThreeGlobal.TableRational

/-!
# All intersection dimensions under one identification of the solutions

The same relabeling works for every subset of solutions, also for the
empty subset. We will use it first for a field extension and then
across two fields by a common comparison over the rationals.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Equiv Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place

variable {K L E Ω Ψ Γ : Type} [Field K] [Field L] [Field E] {n : ℕ}

/-- Equality of labeled intersection ranks over possibly different fields. -/
def SameRanks (V : Ω → Submodule K (Fin n → K)) (W : Ψ → Submodule L (Fin n → L))
    (e : Ω ≃ Ψ) : Prop :=
  ∀ S : Set Ω, finrank L ↥(⨅ x ∈ S, W (e x)) = finrank K ↥(⨅ x ∈ S, V x)

namespace SameRanks

variable {V : Ω → Submodule K (Fin n → K)} {W : Ψ → Submodule L (Fin n → L)}
    {U : Γ → Submodule E (Fin n → E)} {e : Ω ≃ Ψ} {d : Ψ ≃ Γ}

theorem symm (h : SameRanks V W e) : SameRanks W V e.symm := by
  intro S
  have eq := h (e.symm '' S)
  rw [iInf_image,iInf_image] at eq
  have same : (⨅ x ∈ S, W (e (e.symm x))) = (⨅ x ∈ S, W x) := by simp
  rw [same] at eq
  exact eq.symm

theorem trans (h : SameRanks V W e) (g : SameRanks W U d) : SameRanks V U (e.trans d) := by
  intro S
  have eq := g (e '' S)
  rw [iInf_image,iInf_image] at eq
  exact eq.trans (h S)

theorem pair (h : SameRanks V W e) (x y : Ω) :
    finrank L ↥(W (e x) ⊓ W (e y)) = finrank K ↥(V x ⊓ V y) := by
  have eq := h {x,y}
  rw [iInf_pair (f := fun x => W (e x)),iInf_pair (f := V)] at eq
  exact eq

theorem triple (h : SameRanks V W e) (x y u : Ω) :
    finrank L ↥(W (e x) ⊓ W (e y) ⊓ W (e u)) = finrank K ↥(V x ⊓ V y ⊓ V u) := by
  have eq := h {x,y,u}
  rw [iInf_insert (f := fun x => W (e x)),iInf_insert (f := V),
    iInf_pair (f := fun x => W (e x)),iInf_pair (f := V),← inf_assoc,← inf_assoc] at eq
  exact eq

theorem test (h : SameRanks V W e) (p : Perm Ω) :
    RankTest W (e.permCongr p) ↔ RankTest V p :=
  ByRanks.congr (u := id) (v := id) e Function.injective_id
    Function.injective_id h.pair h.triple p

theorem of_eq {W : Ψ → Submodule K (Fin n → K)}
    (h : ∀ x, W (e x) = V x) : SameRanks V W e := by
  intro S
  rw [← show (fun x => W (e x)) = V from funext h]

theorem of_fieldImage [Finite Ω] {F : Type} [Field F] [Algebra F K] [Algebra F L]
    (f : K →ₐ[F] L) (h : ∀ x, W (e x) = fieldImage f (V x)) : SameRanks V W e := by
  classical
  intro S
  let t := (Set.toFinite S).toFinset
  have eq : fieldImage f (⨅ x ∈ S, V x) = (⨅ x ∈ S, W (e x)) := by
    simpa only [t,Finset.inf_eq_iInf,Set.Finite.mem_toFinset,h] using
      Tables.image_intersections f t V
  rw [← eq,fieldImage_finrank]

end SameRanks

end ThreePlane.Exchange
