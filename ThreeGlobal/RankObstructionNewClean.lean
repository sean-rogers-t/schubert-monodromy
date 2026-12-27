module

public import ThreeGlobal.RankObstructionNewUniversal

/-!
# General simple factors and the extension operation

A simple interval crossing a chosen cut is isomorphic to a simple
interval in either the upper or the lower subquotient. Its general
coordinates transport through this isomorphism.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

def Correspondence.symm (e : Correspondence w M N A B C E) (ab : A ≤ B) :
    Correspondence w N M C E A B where
  f := e.g
  g := e.f
  fm := e.gm
  gm := e.fm
  left := e.right
  right := e.left
  low := e.left_low ab
  high := e.left_high ab
  fromA := e.fromC
  fromC := e.fromA
  dim U V l uv r := by
    have lo := (e.left_low ab).ge.trans (e.gm l)
    have hi := (e.gm r).trans (e.left_high ab).le
    simpa only [e.right _ l (uv.trans r),e.right _ (l.trans uv) r] using
      (e.dim _ _ lo (e.gm uv) hi).symm

def Clean (K : Type) [Field K] [Algebra K L] (w : Weight ι n) (M : Family a L)
    (A B : Subspaces a L) : Prop :=
  ∀ U V, A ≤ U → V ≤ B → Simple w M U V → Universal K M U V

theorem Clean.extend (q : Clean K w M A I) (p : Clean K w M I B)
    (s : Semistable w M) (i : Cut w M I) (l : A ≤ I) (r : I ≤ B) :
    Clean K w M A B := by
  intro U V a b h
  have e := s.sup h.low i
  have t := s.inf h.high e
  have m := h.cover _ t (le_inf h.lt.le le_sup_left) inf_le_left
  rcases m with m|m
  · have g : Simple w M (V ⊓ (U ⊔ I)) V := by rw [m]; exact h
    have k := (s.diamond h.high e).f_simple le_rfl le_rfl g
    rw [(s.diamond h.high e).low,(s.diamond h.high e).high] at k
    have d := (p _ _ le_sup_right (sup_le b (sup_le (h.lt.le.trans b) r)) k).down
      h.high.keep e.keep
    rwa [m] at d
  have le : V ≤ U ⊔ I := inf_eq_left.mp m
  have eq : (V ⊓ I) ⊔ U = V := by rw [modular_right I h.lt.le,sup_comm I,inf_eq_left.mpr le]
  have g : Simple w M U ((V ⊓ I) ⊔ U) := by rw [eq]; exact h
  let d := (s.diamond (s.inf h.high i) h.low).symm inf_le_left
  have k := d.f_simple le_rfl le_rfl g
  rw [d.low,d.high] at k
  have f := (q _ _ (le_inf (le_inf (a.trans h.lt.le) l) a) inf_le_right k).up
  rwa [eq] at f

theorem Clean.of_quotient (h : Clean K w M A B) {Z : Family a L}
    (z : ∀ e x, x ∈ B (armSource e) → Z e *ᵥ x ∈ A (armTarget e)) :
    Clean K w (M + Z) A B := by
  have cut (T : Subspaces a L) (at' : A ≤ T) (tb : T ≤ B) :
      Cut w (M + Z) T ↔ Cut w M T := by
    constructor
    · intro u
      refine ⟨?_,u.zero⟩
      intro e x hx
      have t := u.keep e x hx
      rw [Pi.add_apply,add_mulVec] at t
      exact (Submodule.add_mem_iff_left _ (at' _ (z e _ (tb _ hx)))).mp t
    intro u
    refine ⟨?_,u.zero⟩
    intro e x hx
    rw [Pi.add_apply,add_mulVec]
    exact (T _).add_mem (u.keep e _ hx) (at' _ (z e _ (tb _ hx)))
  intro U V l r s
  have f : Simple w M U V :=
    ⟨(cut U l (s.lt.le.trans r)).mp s.low,(cut V (l.trans s.lt.le) r).mp s.high,s.lt,
      fun T t u v => s.cover T ((cut T (l.trans u) (v.trans r)).mpr t) u v⟩
  obtain ⟨d,P,Y,c,g⟩ := h _ _ l r f
  refine ⟨d,P,Y,c,?_,g.land,g.inj,g.onto⟩
  intro e x hx
  rw [Pi.add_apply,add_mulVec,← sub_sub]
  exact (U _).sub_mem (g.mod e _ hx) (l _ (z e _ (r _ (g.land _ x))))

end ThreePlane.Exchange.Obstruction
