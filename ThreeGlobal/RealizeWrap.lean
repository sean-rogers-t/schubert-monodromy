module

public import ThreeGlobal.ExchangeWreath

/-!
# Exact wreath products with either factor arbitrary

The construction places four new rectangles on the outside of the
tower. The recursive definition of Full adds a coordinate on the
inside. We compare the two orders using actual permutation images.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath

variable {G Q P Ω I Y Λ : Type} [Group G] [Group Q] [Group P]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : P →* Perm Y} {e : Ω ≃ I × Y}

def Coord (π : G →* Perm Ω) (q : Q →* Perm I) (α : P →* Perm Y)
    (e : Ω ≃ I × Y) (g : G) (a : Q) (p : I → P) : Prop :=
  ∀ i y, e (π g (e.symm (i,y))) = (q a i,α (p i) y)

structure Wrap (π : G →* Perm Ω) (q : Q →* Perm I) (α : P →* Perm Y)
    (e : Ω ≃ I × Y) : Prop where
  forward : ∀ g, ∃ a p, Coord π q α e g a p
  backward : ∀ a p, ∃ g, Coord π q α e g a p

theorem wrap_iff {α : Perm Λ →* Perm Y} : Wrap π q α e ↔ Exact π q α e ⊥ := by
  constructor
  · intro h
    refine ⟨fun g => ?_,fun a p _ => h.backward a p⟩
    obtain ⟨a,p,hp⟩ := h.forward g
    exact ⟨a,p,constant_bot _,hp⟩
  intro h
  refine ⟨fun g => ?_,fun a p => h.backward a p (constant_bot _)⟩
  obtain ⟨a,p,_,hp⟩ := h.forward g
  exact ⟨a,p,hp⟩

theorem wrap_of_vertical
    (upper : ∀ g, ∃ a p, Coord π q α e g a p)
    (covers : ∀ a, ∃ g p, Coord π q α e g a p)
    (vertical : ∀ p, ∃ g, Coord π q α e g 1 p) : Wrap π q α e := by
  refine ⟨upper,fun a p => ?_⟩
  obtain ⟨g,r,hg⟩ := covers a
  obtain ⟨h,hh⟩ := vertical (fun i => (r i)⁻¹ * p i)
  refine ⟨g*h,fun i y => ?_⟩
  rw [map_mul,Perm.mul_apply,← e.symm_apply_apply (π h _),hh i,map_one,Perm.one_apply,hg i,
    ← Perm.mul_apply,← map_mul,mul_inv_cancel_left]

def wreathGroup (q : Q →* Perm I) (α : P →* Perm Y) : Subgroup (Perm (I × Y)) where
  carrier := {s | ∃ a p, ∀ i y, s (i,y) = (q a i,α (p i) y)}
  one_mem' := ⟨1,fun _ => 1,fun i y => by rw [map_one,map_one]; rfl⟩
  mul_mem' := by
    rintro s t ⟨a,p,hs⟩ ⟨b,r,ht⟩
    exact ⟨a*b,fun i => p (q b i) * r i,fun i y => by
      rw [Perm.mul_apply,ht,hs,map_mul,map_mul]; rfl⟩
  inv_mem' := by
    rintro s ⟨a,p,hs⟩
    refine ⟨a⁻¹,fun i => (p (q a⁻¹ i))⁻¹,fun i y => ?_⟩
    apply s.injective
    rw [hs (q a⁻¹ i),map_inv,map_inv]
    simp

abbrev wreath (q : Q →* Perm I) (α : P →* Perm Y) := (wreathGroup q α).subtype

def coordinatePerm (q : Q →* Perm I) (α : P →* Perm Y) (a : Q) (p : I → P) :
    Perm (I × Y) where
  toFun x := (q a x.1,α (p x.1) x.2)
  invFun x := ((q a)⁻¹ x.1,(α (p ((q a)⁻¹ x.1)))⁻¹ x.2)
  left_inv := by rintro ⟨i,y⟩; simp
  right_inv := by rintro ⟨i,y⟩; simp

theorem wreath_wrap (q : Q →* Perm I) (α : P →* Perm Y) :
    Wrap (wreath q α) q α (Equiv.refl _) :=
  ⟨fun s => s.property, fun a p =>
    ⟨⟨coordinatePerm q α a p,a,p,fun _ _ => rfl⟩,fun _ _ => rfl⟩⟩

theorem Wrap.same (h : Wrap π q α e) : SameAction π (wreath q α) e := by
  constructor
  · intro g
    obtain ⟨a,p,hp⟩ := h.forward g
    refine ⟨⟨coordinatePerm q α a p,a,p,fun _ _ => rfl⟩,fun x => ?_⟩
    obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
    rw [e.apply_symm_apply,hp i]
    rfl
  intro s
  obtain ⟨a,p,hs⟩ := s.property
  obtain ⟨g,hg⟩ := h.backward a p
  refine ⟨g,fun x => ?_⟩
  obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
  rw [e.apply_symm_apply,hg i]
  exact (hs i y).symm

end ThreePlane.Exchange.Realize
