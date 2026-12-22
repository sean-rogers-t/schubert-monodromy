module

public import Schubert.PenMemberLine

@[expose] public section

/-!
# Connectivity of the transverse part of the entire pencil

A nonvanishing polynomial certifies one transverse member. From its
frame to a frame of any other transverse member, choose a path in the
interpolation parameter avoiding the finitely many roots except possibly
at the endpoint. This also reaches transverse members outside the
certifying open, including the member at infinity.
-/

noncomputable section
namespace Schubert.PenMember
open PenFlag Global FrameMap Intrinsic Analytic FrameInputs Pair MvPolynomial
open scoped Polynomial unitInterval

private theorem parameter_path {J : Type} (x y : J → ℂ) {p : MvPolynomial J ℚ}
    (hp : aeval x p ≠ 0) :
    ∃ γ : Path (0 : ℂ) 1, ∀ s, aeval (interpolate x y (γ s)) p ≠ 0 ∨ γ s = 1 := by
  let u : J → ℂ[X] := fun j => Polynomial.C (x j) + Polynomial.X * Polynomial.C (y j - x j)
  let f : ℂ[X] := aeval u p
  have eval (s : ℂ) : f.eval s = aeval (interpolate x y s) p := by
    unfold f
    rw [Pair.eval_tuple]
    congr 2
    funext j
    simp [u,interpolate]
  have hn : f.eval 0 ≠ 0 := by rwa [eval,interpolate_zero]
  have hf : f ≠ 0 := fun h => hn (by rw [h,Polynomial.eval_zero])
  let bad := {s | f.IsRoot s} \ {1}
  have count : bad.Countable :=
    (Polynomial.finite_setOfPred_isRoot hf).countable.mono Set.sdiff_subset
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have h₀ : (0 : ℂ) ∈ badᶜ := fun h => hn h.1
  have h₁ : (1 : ℂ) ∈ badᶜ := fun h => h.2 rfl
  obtain ⟨γ,hγ⟩ := (count.isPathConnected_compl_of_one_lt_rank rank).joinedIn _ h₀ _ h₁
  refine ⟨γ,fun s => or_iff_not_imp_right.mpr ?_⟩
  intro ne
  rw [← eval]
  exact fun he => hγ s ⟨he,ne⟩

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}
    (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ) (h : Adapted i x v)

theorem present_eq_member {Y : Good α β a} {t : Option ℂ} (e : Y.val = family i x v t) :
    (present Y).val = member i x v h t := by
  funext j
  apply Module.Grassmannian.ext
  exact congrArg (fun y : TargetSpace α β a => planes y j) e

variable {p : MvPolynomial (TgtIdx α β a) ℚ}

/-- Connectivity concerns the actual transverse subspace in the
Grassmannians, independently of which polynomial certifies the origin. -/
theorem connected (ok : PenPresent.Valid p) (hp : aeval x p ≠ 0) :
    PathConnectedSpace ↥(domain (flagOf i x v h)) := by
  let X : Good α β a := ⟨(tEquiv (a:=a)).symm x,ok x hp⟩
  have hX : present X ∈ domain (flagOf i x v h) := by
    change Belongs _ (present X).val
    rw [present_eq_member i x v h (Y:=X) (family_zero i x v).symm]
    exact member_belongs i x v h _
  let z : domain (flagOf i x v h) := ⟨present X,hX⟩
  suffices ∀ B : domain (flagOf i x v h), Joined z B from
    ⟨⟨z⟩,fun B C => (this B).symm.trans (this C)⟩
  intro B
  obtain ⟨t,ht⟩ := ((member_bij i x v h).2 _).mp B.property
  let Y := family i x v t
  let y := tEquiv (a:=a) Y
  obtain ⟨γ,hγ⟩ := parameter_path x y hp
  let W (s : I) := (tEquiv (a:=a)).symm (interpolate x y (γ s))
  have end_eq (s : I) (hs : γ s = 1) : W s = Y := by
    unfold W y
    rw [hs,interpolate_one,LinearEquiv.symm_apply_apply]
  have good (s : I) : ∃ inj : ∀ j, Function.Injective (frame (W s) j),
      Transverse (a:=a) (inputPoints (W s) inj) := by
    rcases hγ s with h₁|h₁
    · exact ok _ h₁
    · rw [end_eq s h₁]
      refine ⟨(pencil_of_adapted i h).inj t,?_⟩
      change Transverse (a:=a) (member i x v h t)
      rw [ht]
      exact B.val.property
  let Z (s) : Good α β a := ⟨W s,good s⟩
  have cz : Continuous Z :=
    (target_continuous ((interpolate_continuous x y).comp γ.continuous)).subtype_mk _
  have mem (s) : present (Z s) ∈ domain (flagOf i x v h) :=
    interpolate_belongs i x v h t (γ s) (good s).choose
  refine ⟨⟨⟨fun s => ⟨present (Z s),mem s⟩,
    (continuous_present.comp cz).subtype_mk _⟩,Subtype.ext ?_,Subtype.ext (Subtype.ext ?_)⟩⟩
  · apply congrArg present
    apply Subtype.ext
    change W 0 = (tEquiv (a:=a)).symm x
    unfold W
    rw [γ.source,interpolate_zero]
  · exact (present_eq_member i x v h (Y:=Z 1) (end_eq 1 γ.target)).trans ht

end Schubert.PenMember
