module

public import ThreeGlobal.ExchangeBitsCode
public import ThreeGlobal.ExchangeClosureFlags
public import ThreeGlobal.ExchangeQuery
public import ThreeGlobal.ExchangeGridFlags

/-!
# The triple queries on a labeled solution set
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

open Module

variable {E : Type} [Field E] {n : ℕ} (V : Ω → Submodule E (Fin n → E))

abbrev Tests (Ω : Type) := Ω × Ω × Ω

def equilateral (t : Tests Ω) : Prop :=
  finrank E ↥(V t.1 ⊓ V t.2.1) = finrank E ↥(V t.1 ⊓ V t.2.2) ∧
    finrank E ↥(V t.1 ⊓ V t.2.1) = finrank E ↥(V t.2.1 ⊓ V t.2.2)

def query (σ : Perm Ω) (t : Tests Ω) : ℕ :=
  finrank E ↥(V (σ t.1) ⊓ V (σ t.2.1) ⊓ V (σ t.2.2))

def replyAt (t : Tests Ω) (σ : pairRanks V) := query V σ.val t

/-- A code for cosets of the actual image. This makes no assertion of normality. -/
structure BitTable (π : G →* Perm Ω) (f : pairRanks V → B → Bool) : Prop where
  onto : Function.Surjective f
  fibers : ∀ u v, f u = f v ↔ ∃ g, ∀ x, π g (u.val x) = v.val x
  one : OneBit f (replyAt V)
  detects : ∀ d, (∀ t, equilateral V t → replyAt V t d = replyAt V t 1) → f d = f 1

theorem Tower.table (a : Tower π xs) (pairs : pairClosure π = pairRanks V)
    (test : ∀ σ, (∃ g, π g = σ) ↔ RankTest V σ)
    (inv : ∀ g t, query V (π g) t = query V 1 t) :
    ∃ B : Type, Finite B ∧ Nat.card B = mirrorCount xs ∧
      ∃ f : pairRanks V → B → Bool, BitTable V π f := by
  obtain ⟨z,nz⟩ := a.numbering
  obtain ⟨B,hB,nb,b,coord,loc⟩ := nz.coordinates
  have rel (p : Perm Ω) : p ∈ pairRanks V ↔ ∀ x y, z (p x) (p y) = z x y := by
    rw [← pairs,nz.mem_pairClosure]
  let e : ↥(pairRanks V) ≃ Isometries z := Equiv.subtypeEquivRight rel
  refine ⟨B,hB,nb,b ∘ e,coord.onto.comp e.surjective,
    fun u v => coord.fibers (e u) (e v),?_,?_⟩
  · rintro ⟨x,y,v⟩
    have ok (p q : pairRanks V) (h : ThreeMoves π x y v (e p) (e q)) :
        replyAt V (x,y,v) p = replyAt V (x,y,v) q := by
      obtain ⟨g,hx,hy,hv⟩ := h
      have eq := inv g ((e p).val x,(e p).val y,(e p).val v)
      simp only [query,Perm.one_apply] at eq
      rw [hx,hy,hv] at eq
      exact eq.symm
    rcases loc x y v with all|⟨i,hi⟩
    · exact .inl fun p q => ok p q (all _ _)
    exact .inr ⟨i,fun p q eq => ok p q (hi _ _ eq)⟩
  intro p agree
  apply (coord.fibers _ _).mpr
  obtain ⟨g,hg⟩ := (test p.val).mpr ⟨p.prop,
    fun x y v a b => agree (x,y,v) ⟨a,b⟩⟩
  refine ⟨g⁻¹,fun x => ?_⟩
  change π g⁻¹ (p.val x) = x
  rw [map_inv,hg]
  exact p.val.symm_apply_apply x

end ThreePlane.Exchange.Wreath
