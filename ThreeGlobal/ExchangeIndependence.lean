module

public import ThreeGlobal.ExchangeOrbital
public import ThreeGlobal.ExchangeRectangle
public import ThreeGlobal.ExchangeLocal

/-!
# Independence on the realized cuts

At a transformed solution the stabilizer can realize any prescribed
combination of its two actions. Applying this to a single orbit of
ordered edges gives the full rectangle, without a choice of a splitting.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable [Fintype ι] {b d t : VectorZ ι n}


variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
variable {X Y Z : Fiber ar r}

omit [IsAlgClosed L] in
theorem Edge.lower_zero (e : Edge b X Y) (iso : Isotropic r b) :
    euler (rk (X.val ⊓ Y.val)) (rk X.val - rk (X.val ⊓ Y.val)) = 0 := by
  rw [e.ranks.1, X.property.2, sub_sub_cancel]
  exact iso.lower

omit [IsAlgClosed L] in
theorem Edge.upper_zero (e : Edge b X Y) (iso : Isotropic r b) :
    euler (rk (X.val ⊔ Y.val) - rk X.val) (dims ι n - rk (X.val ⊔ Y.val)) = 0 := by
  rw [e.ranks.2, sup_comm, ← shift_alt, show shift Y.val X.val = b from e.symm]
  exact iso.upper

theorem Problem.project_left (q : Problem K ar r) (iso : Isotropic r b)
    (g : fixing K ar) (hg : action K ar r g X = X) :
    ∃ l : fixing K ar, action K ar r l X = X ∧
      (∀ Y, Edge b X Y → move l (X.val ⊓ Y.val) = move g (X.val ⊓ Y.val)) ∧
      (∀ Y, Edge b X Y → move l (X.val ⊔ Y.val) = X.val ⊔ Y.val) := by
  have h := congrArg Subtype.val hg
  obtain ⟨τ,ha,ht,lo,up⟩ := supported_cuts q.free (X.balanced q.zero) g.val
    g.property (congrFun h)
  refine ⟨⟨τ,ha⟩,Subtype.ext (funext ht),fun Y e => ?_,fun Y e => ?_⟩
  · exact funext (lo _ (X.property.1.inf Y.property.1) inf_le_left (e.lower_zero iso))
  · exact funext (up _ (X.property.1.sup Y.property.1) le_sup_left (e.upper_zero iso))

theorem Problem.mix (q : Problem K ar r) (iso : Isotropic r b)
    (g h : fixing K ar) (hg : action K ar r g X = X) (hh : action K ar r h X = X) :
    ∃ l : fixing K ar, action K ar r l X = X ∧
      (∀ Y, Edge b X Y → move l (X.val ⊓ Y.val) = move g (X.val ⊓ Y.val)) ∧
      (∀ Y, Edge b X Y → move l (X.val ⊔ Y.val) = move h (X.val ⊔ Y.val)) := by
  have he : action K ar r (h⁻¹ * g) X = X := by
    rw [map_mul, Equiv.Perm.mul_apply, hg, map_inv]
    exact (action K ar r h).symm_apply_eq.mpr hh.symm
  obtain ⟨p,hp,lo,up⟩ := q.project_left iso _ he
  refine ⟨h*p, by rw [map_mul,Equiv.Perm.mul_apply,hp,hh],fun Y e => ?_, fun Y e => ?_⟩
  · rw [move_mul,lo Y e,move_mul,back_move]
  · rw [move_mul,up Y e]

theorem Orbital.rectangular (o : Orbital K ar r b) (q : Problem K ar r)
    (iso : Isotropic r b) : Rectangular ar r b := by
  intro X Y Z e f
  obtain ⟨g,hg,hy⟩ := o _ _ _ _ e f
  obtain ⟨l,hl,lo,up⟩ := q.mix iso 1 g (by rw [map_one]; rfl) hg
  refine ⟨action K ar r l Y,hl ▸ e.transport l,?_,?_⟩
  · have u := lo Y e
    rw [map_inf, move_one, ← action_val (r := r), ← action_val (r := r)] at u
    rwa [hl] at u
  · have u := up Y e
    rw [map_sup, map_sup, ← action_val (r := r), ← action_val (r := r),
      ← action_val (r := r), ← action_val (r := r)] at u
    rwa [hl,hg,hy] at u

end ThreePlane.Exchange
