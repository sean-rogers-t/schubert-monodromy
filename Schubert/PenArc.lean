module

public import Schubert.AnalyticSwap
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Isolating a transposition from a single lifted arc

The distinguished lift has different endpoints over the same base
point. The remaining d−2 lifts are continuous sections over a common
neighborhood and therefore return to their starting points. Only
these sections and one nonclosed lift are needed.
-/

namespace Schubert.Analytic
open Set Topology
open scoped unitInterval Classical

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

theorem swap_of_lift_near (f : E → B) (s : Set B)
    (hcover : IsCoveringMap (s.restrictPreimage f))
    (d : ℕ) (count : ∀ b : s, Finite {x // s.restrictPreimage f x = b} ∧
      Nat.card {x // s.restrictPreimage f x = b} = d)
    (z : I → E) (hz : Continuous z) (hf : Continuous (f ∘ z))
    (loop : f (z 0) = f (z 1)) (move : z 0 ≠ z 1)
    (mem : ∀ t, f (z t) ∈ s)
    (W : Set B) (stayW : ∀ t, f (z t) ∈ W)
    (V : Set B) (stay : ∀ t, f (z t) ∈ V)
    (w : Fin (d-2) → B → E) (cw : ∀ i, ContinuousOn (w i) V)
    (sections : ∀ i y, y ∈ V → f (w i y) = y)
    (inj : ∀ y ∈ V, Function.Injective (fun i => w i y)) :
    ∃ b : s, ∃ γ : Path b b, (∀ t, (γ t).val ∈ W) ∧
      (hcover.monodromyPerm b (.of (.mk γ))).IsSwap := by
  let p := s.restrictPreimage f
  let b : s := ⟨f (z 0),mem 0⟩
  let γ : Path b b :=
    ⟨⟨fun t => ⟨f (z t),mem t⟩,hf.subtype_mk _⟩,rfl,Subtype.ext loop.symm⟩
  let α : FundamentalGroup s b := .of (.mk γ)
  let τ := hcover.monodromyPerm b α
  refine ⟨b,γ,stayW,?_⟩
  have transport (x : p ⁻¹' {b}) (u : C(I, f ⁻¹' s))
      (hu : ∀ t, f (u t).val = f (z t)) (hx : u 0 = x.val) :
      (τ x).val = u 1 :=
    hcover.monodromy_eq_apply_one (γ:=γ) (e:=x) (Γ:=u)
      (funext fun t => Subtype.ext (hu t)) hx
  let a : C(I, f ⁻¹' s) := ⟨fun t => ⟨z t,mem t⟩,hz.subtype_mk _⟩
  let x : p ⁻¹' {b} := ⟨a 0,rfl⟩
  have mx : τ x ≠ x := by
    intro e
    have eq := transport x a (fun _ => rfl) rfl
    rw [e] at eq
    exact move (congrArg Subtype.val eq)
  have eq (i) (t) : f (w i (f (z t))) = f (z t) := sections i _ (stay t)
  let u (i) : C(I, f ⁻¹' s) :=
    ⟨fun t => ⟨w i (f (z t)),show f (w i (f (z t))) ∈ s by rw [eq]; exact mem t⟩,
      ((cw i).comp_continuous hf stay).subtype_mk _⟩
  let v (i) : p ⁻¹' {b} := ⟨u i 0,Subtype.ext (eq i 0)⟩
  have : Finite (p ⁻¹' {b}) := (count b).1
  refine swap_of_fixed (X:=↥(p ⁻¹' {b})) (count b).2 τ ⟨x,mx⟩ v ?_ ?_
  · intro i j h
    exact inj _ (stay 0) (congrArg (fun x : p ⁻¹' {b} => x.val.val) h)
  · intro i
    apply Subtype.ext
    rw [transport (v i) (u i) (eq i) rfl]
    exact Subtype.ext (congrArg (w i) loop.symm)

theorem swap_of_arc_near [T2Space E] (f : E → B) (s : Set B)
    (hcover : IsCoveringMap (s.restrictPreimage f))
    (d : ℕ) (count : ∀ b : s, Finite {x // s.restrictPreimage f x = b} ∧
      Nat.card {x // s.restrictPreimage f x = b} = d)
    (Z : ℂ → E) (hZ : Continuous Z) (hf : Continuous (f ∘ Z))
    (even : ∀ t, f (Z t) = f (Z (-t)))
    (ne : ∀ t, t ≠ 0 → Z t ≠ Z (-t)) (bad : {t | f (Z t) ∉ s}.Countable)
    (U : Fin (d-2) → E) (inj : Function.Injective U)
    (over : ∀ i, f (U i) = f (Z 0)) (charts : IsLocalHomeomorphOn f (Set.range U)) :
    ∀ W ∈ 𝓝 (f (Z 0)), ∃ b : s, ∃ γ : Path b b, (∀ t, (γ t).val ∈ W) ∧
      (hcover.monodromyPerm b (.of (.mk γ))).IsSwap := by
  intro W hW
  obtain ⟨V,op,hb,w,cw,hw,iw⟩ := local_sections f _ U inj over charts
  obtain ⟨t,nt,γ,hγ⟩ := small_antipodes (s := (f ∘ Z) ⁻¹' s) bad ((f ∘ Z) ⁻¹' (V ∩ W))
    (hf.continuousAt.preimage_mem_nhds (Filter.inter_mem (op.mem_nhds hb) hW))
  refine swap_of_lift_near f s hcover d count (Z ∘ γ) (hZ.comp γ.continuous)
    (hf.comp γ.continuous) ?_ ?_ (fun x => (hγ x).2)
    W (fun x => (hγ x).1.2) V (fun x => (hγ x).1.1) w cw hw iw
  · simpa only [Function.comp_apply,γ.source,γ.target] using even t
  · simpa only [Function.comp_apply,γ.source,γ.target] using ne t nt

end Schubert.Analytic
