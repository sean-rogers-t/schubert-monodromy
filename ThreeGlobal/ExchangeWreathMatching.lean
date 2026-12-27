module

public import ThreeGlobal.ExchangeWreathLinked

/-!
# Consistency of the matchings

For three or more letters a permutation is determined by the intertwining
condition for all vertical swaps. For two letters the simultaneous signs
provide one test point in each fiber, which determines each matching.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G I Ω Λ D : Type} [Group G] {π : G →* Perm Ω}
  {e : Ω ≃ I × Λ} {M : I → I → Λ → Λ → D}
  [Fintype Λ] [LinearOrder D] [DecidableEq Λ] {i j k : I}

/-- The uniqueness of a vertical intertwiner for fibers of size at least three. -/
theorem Swaps.intertwiner_unique (s : Swaps π e M) (two : Fintype.card Λ ≠ 2)
    {f f' : Λ → Λ} (inj : Function.Injective f)
    (hf : ∀ g σ, Vertical π e g σ → ∀ x, f (σ i x) = σ k (f x))
    (hf' : ∀ g σ, Vertical π e g σ → ∀ x, f' (σ i x) = σ k (f' x))
    (x : Λ) : f x = f' x := by
  by_contra ne
  obtain ⟨c,hc,dc⟩ := third_of_not_two two ne
  obtain ⟨g,σ,hg,p⟩ := s.realize k (f' x) c dc.symm
  have fixed : σ i x = x := inj (by
    rw [hf g σ hg,p.here,swap_apply_of_ne_of_ne ne hc.symm])
  have h := hf' g σ hg x
  rw [fixed,p.here,swap_apply_left] at h
  exact dc h.symm

theorem Swaps.chosen_of_sign (s : Swaps π e M) (two : Fintype.card Λ = 2)
    (h : Varies (M i j)) {a b c : Λ} (ne : b ≠ a) (lt : M i j a c < M i j b c) :
    s.matching h a = c := by
  apply (s.rows i j).unique_chosen h (s.matched h a)
  intro x hx
  have xb := (pair_exhausts two ne x).resolve_right hx
  rw [xb]
  exact ⟨lt.ne,fun _ => lt⟩

theorem agree_of_two (two : Fintype.card Λ = 2) {f f' : Λ → Λ}
    (inj : Function.Injective f) (inj' : Function.Injective f')
    {a : Λ} (agree : f a = f' a) (x : Λ) : f x = f' x := by
  by_contra ne
  have ax : a = x := by
    rcases pair_exhausts two ne (f a) with h|h
    · exact inj h
    exact inj' (agree.symm.trans h)
  exact ne (ax ▸ agree)

variable [Nontrivial Λ]

/-- Composition of matchings agrees with the direct matching. -/
theorem Swaps.compose (s : Swaps π e M) (ij : Varies (M i j)) (jk : Varies (M j k))
    (ik : Varies (M i k)) (x : Λ) :
    s.matching jk (s.matching ij x) = s.matching ik x := by
  by_cases two : Fintype.card Λ = 2
  · obtain ⟨a,b,ab⟩ := exists_pair_ne Λ
    obtain ⟨g,σ,hg,p⟩ := s.realize i a b ab
    have ai := p.active ab
    have aj := (s.pattern_iff hg p ab j).mp ij
    have ak := (s.pattern_iff hg p ab k).mp ik
    obtain ⟨t,sign⟩ := p.signs two
    have chosen {u v : I} (uv : Varies (M u v)) (hu : σ u ≠ 1) (hv : σ v ≠ 1) :
        s.matching uv (t u) = t v :=
      s.chosen_of_sign two uv (sign u v hu hv).1 (sign u v hu hv).2
    exact agree_of_two two ((s.matching jk).injective.comp (s.matching ij).injective)
      (s.matching ik).injective (a := t i) (by
        rw [Function.comp_apply,chosen ij ai aj,chosen jk aj ak,chosen ik ai ak]) x
  exact s.intertwiner_unique (i := i) (k := k) two
    ((s.matching jk).injective.comp (s.matching ij).injective)
    (f' := s.matching ik)
    (fun _ _ hg y => by
      rw [Function.comp_apply,Function.comp_apply,s.match_vertical ij hg,s.match_vertical jk hg])
    (fun _ _ hg => s.match_vertical ik hg) x

def representative (B : Setoid I) (i : I) : I := (Quotient.mk B i).out

theorem representative_rel (B : Setoid I) (i : I) : B.r i (representative B i) :=
  B.symm (Quotient.exact (Quotient.out_eq (Quotient.mk B i)))

theorem representative_eq {B : Setoid I} (h : B.r i j) :
    representative B i = representative B j :=
  congrArg Quotient.out (Quotient.sound h)

/-- Use one representative per class as a common set of letters. -/
def Swaps.chart (s : Swaps π e M) (i : I) : Perm Λ :=
  s.matching (i := i) (j := representative s.classes i) (representative_rel s.classes i)

omit [Nontrivial Λ] in
private theorem match_eq_target (s : Swaps π e M) {k' : I} (eq : k = k')
    (h : Varies (M i k)) (h' : Varies (M i k')) : s.matching h = s.matching h' := by
  subst k'
  rfl

theorem Swaps.chart_relation (s : Swaps π e M) (h : Varies (M i j)) (x : Λ) :
    s.chart j (s.matching h x) = s.chart i x := by
  have jr : Varies (M j (representative s.classes j)) := representative_rel s.classes j
  have ir : Varies (M i (representative s.classes j)) := s.equivalence.trans h jr
  have eq := representative_eq (B := s.classes) h
  exact (s.compose h jr ir x).trans (DFunLike.congr_fun
    (match_eq_target s eq.symm ir (representative_rel s.classes i)) x)

end ThreePlane.Exchange.Wreath

