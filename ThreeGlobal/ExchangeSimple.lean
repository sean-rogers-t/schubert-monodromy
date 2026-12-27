module

public import ThreeGlobal.ExchangeDecrease
public import ThreeGlobal.ExchangeWreathOrbital

/-!
# An isolated nearest transposition suffices on a clique quotient

The assumption here refers to an actual permutation of the original
solutions. It is stronger than inducing a transposition on one part.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Wreath Equiv

namespace Isolated


variable {G Ω I Λ : Type} [Group G] {π : G →* Perm Ω} {f : Ω → I}
  {c : ∀ i, {x // f x = i} ≃ Λ}

theorem supported [DecidableEq Λ] [DecidableEq Ω] (i : I) (u v : Λ)
    {g : G} (h : π g = swap (point c i u) (point c i v)) :
    OnClass π (natural Λ) (coordinates f c) ⊥ g i (swap u v) := by
  constructor
  · intro j e
    change i = j at e
    subst j
    intro y
    change coordinates f c (π g (point c i y)) = (i,swap u v y)
    rw [h]
    by_cases eq : y = u
    · rw [eq,swap_apply_left,swap_apply_left]
      exact (coordinates f c).apply_symm_apply _
    by_cases e' : y = v
    · rw [e',swap_apply_right,swap_apply_right]
      exact (coordinates f c).apply_symm_apply _
    rw [swap_apply_of_ne_of_ne ((point_inj c i).ne eq) ((point_inj c i).ne e'),
      swap_apply_of_ne_of_ne eq e']
    exact (coordinates f c).apply_symm_apply _
  · intro j e y
    have neq (x) : point c j y ≠ point c i x := fun k =>
      e (show i = j by rw [← point_in c i x, ← k,point_in c j y])
    change coordinates f c (π g (point c j y)) = (j,y)
    rw [h,swap_apply_of_ne_of_ne (neq u) (neq v)]
    exact (coordinates f c).apply_symm_apply _

theorem product [Finite I] [Finite Λ] [DecidableEq Ω]
    (q : G →* Perm I) (c : ∀ i, {x // f x = i} ≃ Λ)
    (p : Projects π q f) (h : ∀ x y, f x = f y → x ≠ y → ∃ g, π g = swap x y) :
    Exact π q (natural Λ) (coordinates f c) ⊥ := by
  classical
  apply (p.transport (natural_by_letters π c)).exact_of_local
  intro i t
  induction t using Perm.swap_induction_on with
  | one => exact ⟨1,OnClass.one⟩
  | swap_mul t u v ne ih =>
    obtain ⟨g,hg⟩ := h _ _ ((point_in c i u).trans (point_in c i v).symm) ((point_inj c i).ne ne)
    obtain ⟨a,ha⟩ := ih
    exact ⟨g*a,(supported i u v hg).mul ha⟩

end Isolated

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}


variable {b t : VectorZ ι n}

def SimpleSwap (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r b : VectorZ ι n) : Prop :=
  ∃ X Y : Fiber ar r, Edge b X Y ∧ ∃ g, action K ar r g X = Y ∧ action K ar r g Y = X ∧
    ∀ Z, Z ≠ X → Z ≠ Y → action K ar r g Z = Z

variable [Fintype ι] [CharZero K] [IsAlgClosed L] {f : Fiber ar r → Fiber ar t}

omit [CharZero K] [IsAlgClosed L] in
theorem CliqueMap.projects (p : CliqueMap K ar r b t f) :
    Projects (action K ar r) (action K ar t) f :=
  ⟨fun g => ⟨g,p.equivariant g⟩,fun g => ⟨g,p.equivariant g⟩⟩

theorem SimpleSwap.all [DecidableEq (Fiber ar r)] (s : SimpleSwap K ar r b)
    (q : Problem K ar r) (p : CliqueMap K ar r b t f)
    (X Y : Fiber ar r) (same : f X = f Y) (ne : X ≠ Y) :
    ∃ g, action K ar r g = swap X Y := by
  obtain ⟨U,V,e,h,hu,hv,fix⟩ := s
  obtain ⟨g,rfl,rfl⟩ := q.orbital b U V X Y e (((p.cliques X Y).mp same).resolve_left ne)
  refine ⟨g*h*g⁻¹, Perm.ext fun Z => ?_⟩
  obtain ⟨T,rfl⟩ := (action K ar r g).surjective Z
  rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_apply,Perm.mul_apply]
  by_cases a : T = U
  · rw [a,hu,swap_apply_left]
  by_cases c : T = V
  · rw [c,hv,swap_apply_right]
  rw [fix _ a c,swap_apply_of_ne_of_ne ((action K ar r g).injective.ne a)
    ((action K ar r g).injective.ne c)]

theorem CliqueMap.equip (c : CliqueMap K ar r b t f) (P : Fiber ar r)
    (i : Fiber ar t) :
    Nonempty ({X // f X = f P} ≃ {X // f X = i}) := by
  obtain ⟨g,rfl⟩ := c.target.orbit (f P) i
  refine ⟨(action K ar r g).subtypeEquiv (fun X => ?_)⟩
  change f X = f P ↔ f (action K ar r g X) = action K ar t g (f P)
  rw [c.equivariant,(action K ar t g).injective.eq_iff]

theorem CliqueMap.lift_full (c : CliqueMap K ar r b t f)
    (q : Problem K ar r) (m : Minimum ar r b) (s : SimpleSwap K ar r b)
    (small : Full (action K ar t)) : Full (action K ar r) := by
  classical
  obtain ⟨P,Q,e⟩ := m.attains
  let Λ := {X // f X = f P}
  let u : Λ := ⟨P,rfl⟩
  let v : Λ := ⟨Q,((c.cliques P Q).mpr (Or.inr e)).symm⟩
  have : Nontrivial Λ := ⟨u,v,fun h => m.ne e (congrArg Subtype.val h)⟩
  let := q.finite
  let := c.target.finite
  let := Fintype.ofFinite (Fiber ar t)
  let := Fintype.ofFinite Λ
  let a := fun i => (c.equip P i).some.symm
  have stage := Isolated.product _ a c.projects (s.all q c)
  exact small.natural (invariant_bot _) (fun _ => rfl) stage

end ThreePlane.Exchange
