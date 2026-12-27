module

public import ThreeGlobal.ExchangeWreath

/-!
# A mapped family of fibers

An explicit identification of each fiber gives product coordinates.
Transport can be checked directly on those fibers. No choice of a
group-theoretic section of the base action is needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {B : Setoid I}

/-- Coordinates from a map and a chart on each fiber. -/
def coordinates (f : Ω → I) (c : ∀ i, {x // f x = i} ≃ Y) : Ω ≃ I × Y :=
  (sigmaFiberEquiv f).symm.trans ((sigmaCongrRight c).trans (sigmaEquivProd I Y))

variable {f : Ω → I} {c : ∀ i, {x // f x = i} ≃ Y}

theorem coordinates_apply (x : Ω) : coordinates f c x = (f x,c (f x) ⟨x,rfl⟩) := rfl

theorem coordinates_symm (i : I) (y : Y) :
    (coordinates f c).symm (i,y) = ((c i).symm y).val := rfl

theorem coordinates_fiber (i : I) (y : Y) : f ((coordinates f c).symm (i,y)) = i :=
  ((c i).symm y).property

/-- Transport stated in the original fibers with their chosen charts. -/
def Carries (π : G →* Perm Ω) (α : Perm Λ →* Perm Y)
    (f : Ω → I) (c : ∀ i, {x // f x = i} ≃ Y) (g : G) (i j : I) (p : Perm Λ) : Prop :=
  ∀ x : {x // f x = i}, ∃ h : f (π g x.val) = j, c j ⟨π g x.val,h⟩ = α p (c i x)

theorem carries_iff {g : G} {i j : I} {p : Perm Λ} :
    Carries π α f c g i j p ↔ At π α (coordinates f c) g i j p := by
  constructor
  · intro h y
    obtain ⟨ht,he⟩ := h ((c i).symm y)
    subst j
    rw [(c i).apply_symm_apply] at he
    exact Prod.ext rfl he
  intro h x
  have he := h (c i x)
  rw [coordinates_symm,(c i).symm_apply_apply,coordinates_apply] at he
  have eq := congrArg Prod.fst he
  change f (π g x.val) = j at eq
  subst j
  exact ⟨rfl,congrArg Prod.snd he⟩

/-- The projection realizes the base permutation image in both directions.
The base group can be nonfaithful. -/
structure Projects (π : G →* Perm Ω) (q : Q →* Perm I) (f : Ω → I) : Prop where
  forward : ∀ g, ∃ δ, ∀ x, f (π g x) = q δ (f x)
  backward : ∀ δ, ∃ g, ∀ x, f (π g x) = q δ (f x)

/-- For each actual movement of a fiber, a letter permutation induces the
transport in the given two fiber charts. -/
def ByLetters (π : G →* Perm Ω) (α : Perm Λ →* Perm Y)
    (f : Ω → I) (c : ∀ i, {x // f x = i} ≃ Y) : Prop :=
  ∀ g i j, (∀ x, f x = i → f (π g x) = j) → ∃ p, Carries π α f c g i j p

theorem Projects.transport (pr : Projects π q f) (byLetters : ByLetters π α f c) :
    Transport π q α (coordinates f c) ⊥ := by
  have aux (g : G) (δ : Q) (h : ∀ x, f (π g x) = q δ (f x)) :
      ∃ σ, Constant ⊥ σ ∧ Sends π q α (coordinates f c) g δ σ := by
    have localMove (i : I) := byLetters g i (q δ i) (fun x hx => by rw [h,hx])
    choose σ hσ using localMove
    exact ⟨σ,constant_bot _,fun i => carries_iff.mp (hσ i)⟩
  constructor
  · intro g
    obtain ⟨δ,h⟩ := pr.forward g
    exact ⟨δ,aux g δ h⟩
  intro δ
  obtain ⟨g,h⟩ := pr.backward δ
  exact ⟨g,aux g δ h⟩

/-- A transposition acting in a single fiber and fixing every point outside
it suffices for equality with the full imprimitive wreath product. -/
theorem exact_of_fiber_swap [Finite I] [Finite Λ] [DecidableEq Λ] [Nonempty Y]
    (pr : Projects π q f) (byLetters : ByLetters π α f c)
    (trans : ∀ i j, ∃ δ, q δ i = j)
    (stab : ∀ i p, ∃ g, Carries π α f c g i i p)
    (seed : ∃ i u v g, u ≠ v ∧ Carries π α f c g i i (swap u v) ∧
      ∀ x, f x ≠ i → π g x = x) :
    Exact π q α (coordinates f c) ⊥ := by
  refine exact_of_swap (pr.transport byLetters) trans (fun i p => ?_) ?_
  · obtain ⟨g,hg⟩ := stab i p
    exact ⟨g,carries_iff.mp hg⟩
  obtain ⟨i,u,v,g,uv,hg,off⟩ := seed
  refine ⟨i,u,v,g,uv,carries_iff.mp hg,fun j hj y => ?_⟩
  rw [off _ (by rw [coordinates_fiber (f := f) (c := c)]; exact hj),Equiv.apply_symm_apply,map_one,Perm.one_apply]

/-- Change the common fiber coordinates by an equivariant bijection. -/
theorem Exact.relabel {Z : Type} {β : Perm Λ →* Perm Z} (s : Exact π q α e B)
    (d : Y ≃ Z) (he : ∀ p y, d (α p y) = β p (d y)) :
    Exact π q β (e.trans (prodCongr (Equiv.refl I) d)) B := by
  have aux {g δ σ} (hs : Sends π q α e g δ σ) :
      Sends π q β (e.trans (prodCongr (Equiv.refl I) d)) g δ σ := by
    intro i z
    change prodCongr (Equiv.refl I) d (e (π g (e.symm (i,d.symm z)))) = _
    rw [hs i,prodCongr_apply]
    exact Prod.ext rfl ((he _ _).trans (congrArg (β _) (d.apply_symm_apply z)))
  constructor
  · intro g
    obtain ⟨δ,σ,hc,hs⟩ := s.forward g
    exact ⟨δ,σ,hc,aux hs⟩
  intro δ σ hc
  obtain ⟨g,hg⟩ := s.backward δ σ hc
  exact ⟨g,aux hg⟩

/-- Identify the natural fiber with the one-subsets. -/
def singletons (Λ : Type) : Λ ≃ Subsets Λ 1 :=
  Equiv.ofBijective (fun x => ⟨{x},Finset.card_singleton _⟩) (by
    constructor
    · intro x y h
      exact Finset.singleton_inj.mp (congrArg Subtype.val h)
    intro s
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp s.prop
    exact ⟨x,Subtype.ext hx.symm⟩)

theorem Exact.singletons {a : Ω ≃ I × Λ} (s : Exact π q (MonoidHom.id (Perm Λ)) a B) :
    Exact π q (subsetAction Λ 1) (a.trans (prodCongr (Equiv.refl I) (singletons Λ))) B :=
  s.relabel _ (fun p x => Subtype.ext (Finset.map_singleton p.toEmbedding x).symm)

theorem Iterated.natural [Fintype I] [Fintype Λ] [Nontrivial Λ] {a : Ω ≃ I × Λ}
    {allowSync : Bool} (h : Iterated allowSync q) (inv : Invariant q B)
    (allowed : allowSync = false → B = ⊥) (s : Exact π q (MonoidHom.id (Perm Λ)) a B) :
    Iterated allowSync π :=
  .layer h (by decide) (by have := Fintype.one_lt_card (α := Λ); omega) inv allowed s.singletons

end ThreePlane.Exchange.Wreath
