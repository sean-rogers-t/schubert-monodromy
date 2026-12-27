module

public import ThreeGlobal.ExchangeWreathSync

/-!
# Signed involutions and transitivity on pairs in the same fiber

These are abstract hypotheses on a permutation action. In an application
the existence of a signed involution requires a geometric argument.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G Q I Ω Λ D : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {f : Ω → I} {d : Ω → Ω → D} {g h : G}

/-- All distinct ordered pairs in one fiber, across all the fibers, form one orbit. -/
def Orbital (π : G →* Perm Ω) (f : Ω → I) : Prop :=
  ∀ x y u v, f x = f y → x ≠ y → f u = f v → u ≠ v →
    ∃ h, π h x = u ∧ π h y = v

def PreservesDistance (π : G →* Perm Ω) (d : Ω → Ω → D) : Prop :=
  ∀ g x y, d (π g x) (π g y) = d x y

theorem Orbital.equal (orb : Orbital π f) (dist : PreservesDistance π d)
    {x y u v : Ω} (xy : f x = f y) (hne : x ≠ y) (uv : f u = f v) (hne' : u ≠ v) :
    d x y = d u v := by
  obtain ⟨h,rfl,rfl⟩ := orb x y u v xy hne uv hne'
  exact (dist h x y).symm

variable [LinearOrder D]

/-- An involution over the identity, with one positive end per swapped
pair. Positive ends are closer to one another than to the opposite ends. -/
structure Signed (π : G →* Perm Ω) (f : Ω → I) (d : Ω → Ω → D) (g : G) : Prop where
  vertical : ∀ x, f (π g x) = f x
  involutive : Function.Involutive (π g)
  signs : ∃ S : Set Ω, (∀ x, π g x ≠ x → x ∈ S ∨ π g x ∈ S) ∧
    ∀ x ∈ S, ∀ y ∈ S, d x y < d (π g x) y

/-- The fixed points are precisely the bisector of a swapped pair. -/
theorem Signed.bisector (s : Signed π f d g) (dist : PreservesDistance π d)
    {x : Ω} (hx : π g x ≠ x) (y : Ω) :
    π g y = y ↔ d x y = d (π g x) y := by
  constructor
  · intro eq
    exact (dist g x y).symm.trans (congrArg (d (π g x)) eq)
  intro eq
  by_contra hy
  obtain ⟨S,ends,lt⟩ := s.signs
  have flip : d x (π g y) = d (π g x) y := by
    rw [← dist g (π g x) y,s.involutive]
  have different (z : Ω) (hz : z ∈ S) : d x z ≠ d (π g x) z := by
    rcases ends x hx with h|h
    · exact (lt x h z hz).ne
    have v := lt _ h z hz
    rw [s.involutive] at v
    exact v.ne'
  rcases ends y hy with h|h
  · exact different y h eq
  exact different _ h (by rw [dist,flip,eq])

theorem conjugate_apply (π : G →* Perm Ω) (h g : G) (x : Ω) :
    π (h*g*h⁻¹) (π h x) = π h (π g x) := by
  simp [Perm.mul_apply]

theorem Signed.conjugate (s : Signed π f d g) (dist : PreservesDistance π d)
    (pr : Projects π q f) (h : G) : Signed π f d (h*g*h⁻¹) := by
  obtain ⟨δ,proj⟩ := pr.forward h
  constructor
  · intro x
    obtain ⟨x,rfl⟩ := (π h).surjective x
    rw [conjugate_apply,proj,proj,s.vertical]
  · intro x
    obtain ⟨x,rfl⟩ := (π h).surjective x
    rw [conjugate_apply,conjugate_apply,s.involutive]
  obtain ⟨S,ends,lt⟩ := s.signs
  refine ⟨π h '' S,?_,?_⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := (π h).surjective x
    rw [conjugate_apply] at hx ⊢
    exact (ends x (fun eq => hx (congrArg _ eq))).imp
      (fun u => Set.mem_image_of_mem _ u) (fun u => Set.mem_image_of_mem _ u)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [conjugate_apply,dist,dist]
  exact lt x hx y hy

theorem Signed.move (s : Signed π f d g) (dist : PreservesDistance π d)
    (pr : Projects π q f) (orb : Orbital π f) {x : Ω} (hx : π g x ≠ x)
    {a b : Ω} (ab : f a = f b) (ne : a ≠ b) :
    ∃ k, Signed π f d k ∧ π k a = b := by
  obtain ⟨h,u,v⟩ := orb x (π g x) a b (s.vertical x).symm hx.symm ab ne
  exact ⟨_,s.conjugate dist pr h,by rw [← u,conjugate_apply,v]⟩

/-- In a single fiber, every point other than the two swapped ends is fixed. -/
theorem Signed.other_fixed (s : Signed π f d g) (dist : PreservesDistance π d)
    (orb : Orbital π f) {x y : Ω} (hx : π g x ≠ x) (xy : f x = f y)
    (left : x ≠ y) (right : π g x ≠ y) : π g y = y :=
  (s.bisector dist hx y).mpr (orb.equal dist xy left ((s.vertical x).trans xy) right)

end ThreePlane.Exchange.Wreath

