module

public import ThreeGlobal.ExchangeGridTable
public import ThreeGlobal.ExchangeTripleBridge

/-!
# Transport of labeled tables by a fixed relabeling
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t d : VectorZ ι n} {f : Fiber ar r → Fiber ar t}

variable {X Y Z V W : Fiber ar r} {xs : List (ℕ × ℕ)} {z : Fiber ar r → Fiber ar r → ℕ}
    {c : ℕ}

section
variable {Ω Ψ G H : Type} [Group G] [Group H]
    {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {e : Ω ≃ Ψ}

theorem image_congr_iff (h : SameAction π ρ e) (σ : Perm Ω) :
    (∃ g, π g = σ) ↔ ∃ k, ρ k = e.permCongr σ := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨k,hk⟩ := h.forward g
    refine ⟨k,Perm.ext (fun y => ?_)⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    simp [hk]
  rintro ⟨k,hk⟩
  obtain ⟨g,hg⟩ := h.backward k
  exact ⟨g,Perm.ext fun x => e.injective (by simp [hg,hk])⟩

theorem ByRanks.congr {A B C D : Type} {p : Ω → Ω → A} {t : Ω → Ω → Ω → B}
    {P : Ψ → Ψ → C} {T : Ψ → Ψ → Ψ → D}
    (e : Ω ≃ Ψ) {u : A → C} {v : B → D} (iu : Function.Injective u)
    (iv : Function.Injective v) (hp : ∀ X Y, P (e X) (e Y) = u (p X Y))
    (ht : ∀ X Y Z, T (e X) (e Y) (e Z) = v (t X Y Z)) (σ : Perm Ω) :
    ByRanks P T (e.permCongr σ) ↔ ByRanks p t σ := by
  have eq (X) : e.permCongr σ (e X) = e (σ X) := by simp
  unfold ByRanks
  simp only [e.surjective.forall,eq,hp,ht,iu.eq_iff,iv.eq_iff]

end

open Module

/-- Pair dimensions and the intersection dimensions on equilateral triples. -/
def RankTest {Ω D : Type} [Field D] (V : Ω → Submodule D (Fin n → D))
    (σ : Perm Ω) : Prop :=
  ByRanks (fun X Y => finrank D ↥(V X ⊓ V Y)) (fun X Y Z =>
    finrank D ↥(V X ⊓ V Y ⊓ V Z)) σ

/-- Intersections of every subset of the labeled point set. -/
def AllIntersections {Ω D : Type} [Field D] (V : Ω → Submodule D (Fin n → D))
    (σ : Perm Ω) : Prop :=
  ∀ S : Set Ω, finrank D ↥(⨅ x ∈ S, V (σ x)) = finrank D ↥(⨅ x ∈ S, V x)

theorem AllIntersections.small {Ω D : Type} [Field D] {V : Ω → Submodule D (Fin n → D)}
    {σ : Perm Ω} (h : AllIntersections V σ) : RankTest V σ := by
  constructor
  · intro x y
    have a := h {x,y}
    rw [iInf_pair (f := fun x => V (σ x)),iInf_pair (f := V)] at a
    exact a
  intro x y z _ _
  have a := h {x,y,z}
  rw [iInf_insert (f := fun x => V (σ x)),iInf_insert (f := V),
    iInf_pair (f := fun x => V (σ x)),iInf_pair (f := V),← inf_assoc,← inf_assoc] at a
  exact a

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place

theorem all_of_conjugate {Ω D F : Type} [Field F] [Field D] [Algebra F D]
    (g : D ≃ₐ[F] D) {σ : Perm Ω} {V : Ω → Submodule D (Fin n → D)}
    (h : ∀ x, V (σ x) = conjugatePlane g (V x)) : AllIntersections V σ := by
  intro S
  have eq : (⨅ x ∈ S, V (σ x)) = conjugatePlane g (⨅ x ∈ S, V x) := by
    ext v
    simp only [h,Submodule.mem_iInf,mem_conjugatePlane]
  rw [eq,conjugatePlane_eq_fieldImage,fieldImage_finrank]

end ThreePlane.Exchange
