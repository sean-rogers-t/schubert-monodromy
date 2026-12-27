module

public import ThreeGlobal.ExchangeOrientationSeparation
public import ThreeGlobal.RankObstructionNewWindow
public import ThreeGlobal.BranchLabelIntegralChart
import all ThreeGlobal.ExchangeLocalChart

/-!
# From agreements in graph charts to perturbations

Use one graph for the original and perturbed families. No genericity
of either family and no nonvanishing hypothesis are needed here.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Block.Chart

open Matrix ThreePlane.Pair ThreePlane.Profile CutField Obstruction

variable {K L ι T J : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
  {A : Subspaces d L} {M W : Family d L}
  (a : Chart K d r) {X : a.Graphs L} {e : J ≃ Index d ⊕ T}
  {q : MvPolynomial J K}

theorem outer_fill (h : keeps M A) (u : ∀ v, (a.gauge v).plane (X v) = A v) :
    a.outer (a.fill X M) = M :=
  a.fill_outer (AlgHom.id K L) X M h (fun _ => rfl) u

/-- Only the graph and the retained diagonal are compared. -/
theorem agree_fill {w : Bool} (h : keeps M A)
    (u : ∀ v, (a.gauge v).plane (X v) = A v)
    (k : if w then Obstruction.Window A ⊤ W else Obstruction.Window ⊥ A W) :
    a.family (a.fill X M) w = a.family (a.fill X (M+W)) w := by
  have hz : keeps (M+W) A := by
    cases w
    · exact Obstruction.Window.keep_high k le_rfl h
    exact Obstruction.Window.keep_low k le_rfl h
  let x := a.fill X M
  let y := a.fill X (M+W)
  have fx : a.outer x = M := a.outer_fill h u
  have fy : a.outer y = M+W := a.outer_fill hz u
  have same (v) : a.incl y v = a.incl x v := rfl
  have idem (v) : a.project y v = a.project x v := rfl
  have gr (v) : a.gr x v = X v := rfl
  funext b
  cases w
  · have win : Obstruction.Window ⊥ A W := k
    have v : a.project x (armTarget b) * W b = 0 := by
      apply Matrix.mulVec_injective
      funext t
      rw [Matrix.zero_mulVec,← mulVec_mulVec]
      have z := win.2 b t
      rw [← u,← gr,← a.project_kernel] at z
      exact z
    have f := a.project_move x b
    have g := a.project_move y b
    rw [fx] at f
    rw [fy,idem,idem,Pi.add_apply,Matrix.mul_add,v,add_zero,f] at g
    have u' := congrArg (· * a.push (L := L) (armSource b)) g
    rw [Matrix.mul_assoc,Matrix.mul_assoc,a.project_push,Matrix.mul_one,Matrix.mul_one] at u'
    exact u'
  have win : Obstruction.Window A ⊤ W := k
  have v : W b * a.incl x (armSource b) = 0 := by
    apply Matrix.mulVec_injective
    funext t
    rw [Matrix.zero_mulVec,← mulVec_mulVec]
    apply win.1
    rw [← u,← gr,← a.incl_range]
    exact ⟨t,rfl⟩
  have f := a.incl_move x b
  have g := a.incl_move y b
  rw [fx] at f
  rw [fy,same,same,Pi.add_apply,Matrix.add_mul,v,add_zero,f] at g
  have u' := congrArg (a.retract (L := L) (armTarget b) * ·) g
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a.retract_incl,Matrix.one_mul,Matrix.one_mul] at u'
  exact u'

theorem Agrees.perturb {w : Bool} (ha : a.Agrees e w q)
    (h : keeps M A) (u : ∀ v, (a.gauge v).plane (X v) = A v)
    (k : if w then Obstruction.Window A ⊤ W else Obstruction.Window ⊥ A W) (i j : T →₀ ℕ) :
    (plug K e (values M) q).coeff i * (plug K e (values (M+W)) q).coeff j =
      (plug K e (values (M+W)) q).coeff i * (plug K e (values M) q).coeff j := by
  have hz : keeps (M+W) A := by
    cases w
    · exact Obstruction.Window.keep_high k le_rfl h
    exact Obstruction.Window.keep_low k le_rfl h
  have all : ∀ l ∉ a.discard w, a.fill X M l = a.fill X (M+W) l := by
    intro l hl
    by_contra bad
    apply hl
    constructor
    · rintro t rfl
      exact bad rfl
    rintro ⟨b,r,s⟩ rfl
    exact bad (congrArg (fun B => B b r s) (a.agree_fill h u k))
  have eq := ha L _ _ all i j
  rwa [a.outer_fill h u,a.outer_fill hz u] at eq

theorem perturb_all [Infinite K] {w : Bool} (h : keeps M A) (rA : ranks A = r)
    (agree : ∀ c : Chart K d r, c.Agrees e w q)
    (k : if w then Obstruction.Window A ⊤ W else Obstruction.Window ⊥ A W) (i j : T →₀ ℕ) :
    (plug K e (values M) q).coeff i * (plug K e (values (M+W)) q).coeff j =
      (plug K e (values (M+W)) q).coeff i * (plug K e (values M) q).coeff j := by
  subst r
  obtain ⟨c,Y,eq⟩ := exists_chart K A
  exact (agree c).perturb c h (X := Y) (congrFun eq) k i j

end ThreePlane.Exchange.Block.Chart
