module

public import ThreeGlobal.ExchangeWreathSigns

/-!
# Patterns from a single signed involution

All fibers are identified with the same finite set of letters. These
initial identifications need not respect the matchings.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G Q I Ω Λ D : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {f : Ω → I} {d : Ω → Ω → D} {g : G}
  {c : ∀ i, {x // f x = i} ≃ Λ} {i j : I} {σ : I → Perm Λ}

/-- Reading a point from the chart on its fiber. -/
def point (c : ∀ i, {x // f x = i} ≃ Λ) (i : I) (a : Λ) := (coordinates f c).symm (i,a)

theorem point_in (c : ∀ i, {x // f x = i} ≃ Λ) (i : I) (a : Λ) :
    f (point c i a) = i := coordinates_fiber i a

theorem point_inj (c : ∀ i, {x // f x = i} ≃ Λ) (i : I) :
    Function.Injective (point c i) :=
  fun _ _ h => (Prod.mk.inj ((coordinates f c).symm.injective h)).2

def matrix (c : ∀ i, {x // f x = i} ≃ Λ) (d : Ω → Ω → D) (i j : I) (a b : Λ) :=
  d (point c i a) (point c j b)

theorem At.point_eq {p : Perm Λ} (h : At π (natural Λ) (coordinates f c) g i j p) (a : Λ) :
    π g (point c i a) = point c j (p a) :=
  (coordinates f c).eq_symm_apply.mpr (h a)

theorem PreservesDistance.matrix (dist : PreservesDistance π d)
    {δ : Perm I} (h : ∀ i, At π (natural Λ) (coordinates f c) g i (δ i) (σ i)) :
    Preserves (matrix c d) δ σ := by
  intro i j a b
  unfold Wreath.matrix
  rw [← (h i).point_eq,← (h j).point_eq,dist]

variable [Finite Λ]

theorem natural_by_letters (π : G →* Perm Ω) (c : ∀ i, {x // f x = i} ≃ Λ) :
    ByLetters π (natural Λ) f c := by
  intro g i j sends
  let t (x : {x // f x = i}) : {x // f x = j} := ⟨π g x.val,sends x.val x.property⟩
  have inj : Function.Injective t := fun _ _ h =>
    Subtype.ext ((π g).injective (congrArg Subtype.val h))
  let u := c j ∘ t ∘ (c i).symm
  have hu : Function.Injective u := (c j).injective.comp (inj.comp (c i).symm.injective)
  refine ⟨Equiv.ofBijective u ⟨hu,Finite.injective_iff_surjective.mp hu⟩,fun x =>
    ⟨sends x.val x.property,?_⟩⟩
  change c j (t x) = u (c i x)
  rw [show u (c i x) = c j (t ((c i).symm (c i x))) from rfl,(c i).symm_apply_apply]

variable [LinearOrder D]

theorem Signed.vertical_action (s : Signed π f d g) (c : ∀ i, {x // f x = i} ≃ Λ) :
    ∃ σ, Vertical π (coordinates f c) g σ := by
  choose σ h using fun i => natural_by_letters π c g i i
    (fun x hx => (s.vertical x).trans hx)
  exact ⟨σ,fun i => carries_iff.mp (h i)⟩

section Simple

variable [DecidableEq Λ]

omit [Finite Λ] in
theorem Signed.swap_at (s : Signed π f d g) (dist : PreservesDistance π d)
    (orb : Orbital π f) (vg : Vertical π (coordinates f c) g σ)
    {a b : Λ} (ab : a ≠ b) (eq : π g (point c i a) = point c i b) :
    σ i = swap a b := by
  have moved := (point_inj c i).ne ab
  apply Perm.ext
  intro x
  apply point_inj c i
  rw [← (vg i).point_eq]
  by_cases xa : x = a
  · rw [xa,swap_apply_left,eq]
  by_cases xb : x = b
  · rw [xb,swap_apply_right,← eq,s.involutive]
  rw [swap_apply_of_ne_of_ne xa xb]
  exact s.other_fixed dist orb (x := point c i a) (by rw [eq]; exact moved.symm)
    (by rw [point_in c,point_in c]) ((point_inj c i).ne (Ne.symm xa))
    (by rw [eq]; exact (point_inj c i).ne (Ne.symm xb))

omit [Finite Λ] in
theorem Signed.simple (s : Signed π f d g) (dist : PreservesDistance π d)
    (orb : Orbital π f) (vg : Vertical π (coordinates f c) g σ) (i : I) :
    σ i = 1 ∨ ∃ a b, σ i = swap a b := by
  by_cases h : ∀ x, σ i x = x
  · exact .inl (Perm.ext h)
  obtain ⟨a,ha⟩ := not_forall.mp h
  exact .inr ⟨a,_,s.swap_at dist orb vg (Ne.symm ha) ((vg i).point_eq a)⟩

end Simple

end ThreePlane.Exchange.Wreath

