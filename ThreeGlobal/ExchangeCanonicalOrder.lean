module

public import ThreeGlobal.ExchangeCanonicalFiber
public import ThreeGlobal.ExchangeIntrinsic

/-!
# A full action has an intrinsic ordering of its ordered-pair orbits
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable {Γ X Y : Type} {h : H →* Perm J} {a : I ≃ J}
  {ys : List (ℕ × ℕ)} {v : J → J → ℕ}

/-- An intertwiner between equal-size alphabets preserves the exchange
distance. The local action normalizes the Johnson metric even without
an assumption about which pairs are nearest. -/
theorem local_metric [Fintype Λ] [Fintype Γ] (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (num : Fintype.card Λ = Fintype.card Γ) {c : Subsets Γ j ≃ Subsets Λ j}
    (h : SameAction (subsetAction Γ j) (subsetAction Λ j) c) (x y) :
    Johnson.dist (c x) (c y) = Johnson.dist x y := by
  obtain ⟨f,hf,eq⟩ := congr_letters (Fintype.equivOfCardEq num) j
  obtain ⟨u,rfl⟩ := f.surjective x
  obtain ⟨v,rfl⟩ := f.surjective y
  rw [eq]
  exact Johnson.intrinsic (f.trans c) lo hi (hf.trans h) u v

theorem Exact.same_exchange [Fintype Λ] [Fintype Γ] (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (num : Fintype.card Λ = Fintype.card Γ) {d : Ω ≃ J × Subsets Γ j}
    (s : Exact π q (subsetAction Λ j) e ⊥) (t : Exact π h (subsetAction Γ j) d ⊥)
    (ha : ∀ x, a (e x).1 = (d x).1) (x y) (eq : (e x).1 = (e y).1) :
    exchanges e x y = exchanges d x y := by
  obtain ⟨c,hc⟩ := fiber_coordinate ha (e x).1
  have local_eq := local_metric lo hi num (s.fiber_same t hc) (d x).2 (d y).2
  have ex := hc (d x).2
  have ey := hc (d y).2
  rw [ha,Prod.mk.eta,d.symm_apply_apply] at ex
  rw [eq,ha,Prod.mk.eta,d.symm_apply_apply] at ey
  have sx : (e x).2 = c (d x).2 := congrArg Prod.snd ex
  have sy : (e y).2 = c (d y).2 := congrArg Prod.snd ey
  rw [← sx,← sy] at local_eq
  exact local_eq

theorem Numbering.unique {w : Ω → Ω → ℕ} (a : Numbering π xs z) (d : Numbering π ys w) :
    z = w := by
  induction a generalizing ys with
  | point one =>
    obtain ⟨x,all⟩ := one
    exact funext fun u => funext fun v =>
      ((d.zero u v).mpr ((all u).trans (all v).symm)).symm
  | @layer G Ω Q I Λ _ _ _ _ π q j e xs v prev lo hi s ih =>
    have := prev.tower.full.nonempty
    have := subset_nontrivial lo hi
    have bot := s.bottom prev.tower.full.transitive lo hi
    have equal := (Numbering.layer prev lo hi s).tower.unique d.tower
    cases d with
    | point => contradiction
    | @layer _ _ H J Γ _ _ _ _ _ h k c ts u before low high t =>
      obtain ⟨head,_⟩ := List.cons.inj equal
      obtain ⟨size,rfl⟩ := Prod.mk.inj head
      have := before.tower.full.nonempty
      have := subset_nontrivial low high
      have other := t.bottom before.tower.full.transitive low high
      obtain ⟨f,hf⟩ := equiv_of_fibers (bot.unique other)
      have same := same_base hf s.transport.projects t.transport.projects
      have tail := ih (before.transfer same.symm)
      funext x y
      have id (i k) : v i k = u (f i) (f k) := congrFun (congrFun tail i) k
      have rel : (e x).1 = (e y).1 ↔ (c x).1 = (c y).1 := by
        rw [← hf,← hf,f.injective.eq_iff]
      rw [stepNumber,stepNumber]
      by_cases eq : (e x).1 = (e y).1
      · rw [ite_eq_left eq,ite_eq_left (rel.mp eq)]
        exact s.same_exchange lo hi size t hf x y eq
      rw [ite_eq_right eq,ite_eq_right (mt rel.mpr eq),id,hf,hf]

theorem Numbering.identify {w : Ψ → Ψ → ℕ} (a : Numbering π xs z) (b : Numbering ρ ys w)
    {f : Ω ≃ Ψ} (h : SameAction π ρ f) (x y) : w (f x) (f y) = z x y :=
  congrFun (congrFun ((b.transfer h.symm).unique a) x) y

end ThreePlane.Exchange.Wreath
