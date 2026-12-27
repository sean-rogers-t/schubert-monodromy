module

public import ThreeGlobal.ExchangeRecoverClassify

/-!
# What the unadorned pair-orbit data remember

A permutation isomorphism preserves the equivalence relation on
ordered pairs. The latter also determines every invariant partition,
without using the order of geometric distances.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Realize

variable {G H A Ω Ψ Φ : Type} [Group G] [Group H] [Group A] {π : G →* Perm Ω}
  {ρ : H →* Perm Ψ} {α : A →* Perm Φ} {f : Ω ≃ Ψ} {l : Ψ ≃ Φ}

/-- Equivalence of ordered-pair orbit relations. No numerical labels,
distances or ordering of off-diagonal orbits are part of this datum. -/
def PairData (π : G →* Perm Ω) (ρ : H →* Perm Ψ) (f : Ω ≃ Ψ) : Prop :=
  ∀ x y z w, PairOrbit π x y z w ↔ PairOrbit ρ (f x) (f y) (f z) (f w)

theorem PairData.of_same (h : SameAction π ρ f) : PairData π ρ f :=
  fun _ _ _ _ => PairOrbit.relabel h

theorem PairData.symm (h : PairData π ρ f) : PairData ρ π f.symm := by
  intro x y z w
  rw [h (f.symm x),f.apply_symm_apply,f.apply_symm_apply,f.apply_symm_apply,f.apply_symm_apply]

theorem PairData.trans (h : PairData π ρ f) (k : PairData ρ α l) :
    PairData π α (f.trans l) := fun x y z w => (h x y z w).trans (k _ _ _ _)

/-- Inclusion of every invariant equivalence via relabeling. -/
theorem PairData.pull (h : PairData π ρ f) {S : Setoid Ψ} (inv : Invariant ρ S) :
    Invariant π (S.comap f) := by
  intro g x y
  obtain ⟨k,hx,hy⟩ := (h x y (π g x) (π g y)).mp ⟨g,rfl,rfl⟩
  change S.r (f (π g x)) (f (π g y)) ↔ S.r (f x) (f y)
  rw [← hx,← hy]
  exact inv _ _ _

theorem PairData.invariant_iff (h : PairData π ρ f) (S : Setoid Ψ) :
    Invariant π (S.comap f) ↔ Invariant ρ S := by
  refine ⟨fun inv => ?_,h.pull⟩
  have a := h.symm.pull inv
  intro g x y
  have b := a g x y
  change S.r (f (f.symm (ρ g x))) (f (f.symm (ρ g y))) ↔
    S.r (f (f.symm x)) (f (f.symm y)) at b
  simpa using b

theorem natural_moves (x y : Ω) : ∃ p, MonoidHom.id (Perm Ω) p x = y := by
  classical
  exact ⟨swap x y,swap_apply_left _ _⟩

theorem natural_orbit {x y z w : Ω} :
    PairOrbit (MonoidHom.id (Perm Ω)) x y z w ↔ (x = y ↔ z = w) := by
  classical
  constructor
  · rintro ⟨g,rfl,rfl⟩
    exact g.injective.eq_iff.symm
  intro eq
  let p := swap x z
  have px : p x = z := swap_apply_left _ _
  by_cases h : x = y
  · exact ⟨p,px,by rw [← h,← eq.mp h]; exact px⟩
  have ne : p y ≠ z := fun r => h (p.injective (px.trans r.symm))
  exact ⟨swap (p y) w * p,
    (show swap (p y) w (p x) = z by
      rw [px,swap_apply_of_ne_of_ne (Ne.symm ne) (mt eq.mpr h)]),swap_apply_left _ _⟩

/-- The orbitals of a full product are obtained by replacing the base
diagonal with the pair orbitals of the inner action. -/
theorem wreath_orbit (moves : ∀ a b, ∃ h, ρ h a = b)
    {x y z w : Ω × Ψ} :
    PairOrbit (wreath π ρ) x y z w ↔
      PairOrbit π x.1 y.1 z.1 w.1 ∧ (x.1 = y.1 → PairOrbit ρ x.2 y.2 z.2 w.2) := by
  classical
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  rcases z with ⟨k,c⟩
  rcases w with ⟨m,d⟩
  constructor
  · rintro ⟨s,u,v⟩
    rw [← u,← v]
    obtain ⟨g,p,hs⟩ := s.property
    change PairOrbit π i j (s.val (i,a)).1 (s.val (j,b)).1 ∧
      (i = j → PairOrbit ρ a b (s.val (i,a)).2 (s.val (j,b)).2)
    rw [hs i,hs j]
    exact ⟨⟨g,rfl,rfl⟩,fun e => by subst j; exact ⟨p i,rfl,rfl⟩⟩
  rintro ⟨⟨g,hi,hj⟩,p⟩
  have ex : ∃ σ : Ω → H, ρ (σ i) a = c ∧ ρ (σ j) b = d := by
    by_cases eq : i = j
    · obtain ⟨t,ha,hb⟩ := p eq
      exact ⟨fun _ => t,ha,hb⟩
    obtain ⟨t,ha⟩ := moves a c
    obtain ⟨u,hb⟩ := moves b d
    exact ⟨fun l => if i = l then t else u,by simp [ha],by simp [eq,hb]⟩
  obtain ⟨σ,ha,hb⟩ := ex
  exact ⟨⟨coordinatePerm π ρ g σ,g,σ,fun _ _ => rfl⟩,Prod.ext hi ha,Prod.ext hj hb⟩

end ThreePlane.Exchange.Wreath
