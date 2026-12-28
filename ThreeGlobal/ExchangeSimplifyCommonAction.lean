module

public import ThreeGlobal.ExchangeSimplifyCommonSolution
public import ThreeGlobal.ExchangeSimplifyList

/-!
# Exact generic actions after deleting a common line

Different rows may be removed at different labels. Independence of the
quotient coordinates lets us lift the action in both directions. In
particular, the reduction preserves all levels of the tower.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify.Common

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Compute ThreePlane.Duality Realize
open Algorithm.Extension

variable {ι : Type} [Fintype ι] {n k m : ℕ}
  {a : ι → Fin (k+1) → ℕ} {r : ι → Fin (k+1)}

theorem Balanced.closed_action (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (hr : Balanced a m r) (s : Shape a (n+1) m) :
    ∃ f, SameAction (geometricAction K n m (erase a r)) (geometricAction K (n+1) m a) f := by
  obtain ⟨L,_,_,_,x,free⟩ := independent_constants K (Entry ι (Fin (n+1)) (n+1))
  obtain ⟨g,u,big⟩ := array_action s free
  have gx : Presents x g := big.flags
  have tot := hr.total s
  obtain ⟨D⟩ := direction gx free tot
  obtain ⟨h,v,flags,lift,descend⟩ :=
    subarray_action (hr.shape s) Sum.inl_injective (D.free free tot)
  have hq := D.quotient gx flags free tot
  let e := hr.equiv s hq
  let f := (v.trans e).trans u.symm
  have val (Q) : (u (f Q)).val = (v Q).val.comap (project D.v) := by
    change (u (u.symm (e (v Q)))).val = _
    rw [u.apply_symm_apply]
    rfl
  refine ⟨f,?_,?_⟩
  · intro σ
    obtain ⟨τ,fix,act⟩ := lift σ
    have hx := (D.fixes gx free tot τ).mp fix
    obtain ⟨ρ,move⟩ := big.descend τ hx
    refine ⟨ρ,fun Q => u.injective (Subtype.ext ?_)⟩
    rw [val,act,move,val,project_fixed (D.fixed gx free tot hx)]
  intro ρ
  obtain ⟨τ,fix,act⟩ := big.lift ρ
  obtain ⟨σ,move⟩ := descend τ ((D.fixes gx free tot τ).mpr fix)
  refine ⟨σ,fun Q => u.injective (Subtype.ext ?_)⟩
  rw [val,move,act,val,project_fixed (D.fixed gx free tot fix)]

theorem Balanced.action (K : Type) [Field K] [CharZero K]
    (hr : Balanced a m r) (s : Shape a (n+1) m) :
    ∃ f, SameAction (geometricAction K n m (erase a r)) (geometricAction K (n+1) m a) f := by
  obtain ⟨_,u,_⟩ := flag_constants K (AlgebraicClosure K) (hr.shape s)
  obtain ⟨_,v,_⟩ := flag_constants K (AlgebraicClosure K) s
  obtain ⟨_,w⟩ := hr.closed_action (AlgebraicClosure K) s
  exact ⟨_,u.trans (w.trans v.symm)⟩

theorem Balanced.degree (K : Type) [Field K] [CharZero K]
    (hr : Balanced a m r) (s : Shape a (n+1) m) :
    genericDegree K (n+1) m a = genericDegree K n m (erase a r) := by
  obtain ⟨e,_⟩ := hr.action K s
  exact (Nat.card_congr e).symm

theorem Balanced.incidence (K : Type) [Field K] [CharZero K]
    (hr : Balanced a m r) (s : Shape a (n+1) m) :
    ∃ f, SameAction (incidenceAction K n m (erase a r)) (incidenceAction K (n+1) m a) f := by
  obtain ⟨_,u⟩ := hr.action K s
  exact ⟨_,(incidence_flag_ranks K (hr.shape s)).1.trans
    (u.trans (incidence_flag_ranks K s).1.symm)⟩

theorem Balanced.compute_eq [Encodable ι] (hr : Balanced a m r) (s : Shape a (n+1) m) :
    compute s = compute (hr.shape s) := by
  obtain ⟨_,u⟩ := hr.action ℚ s
  exact compute_congr s (hr.shape s) u.symm

theorem classify_erase {d : ℕ} {A : Fin d → Fin (k+1) → ℕ} {R : Fin d → Fin (k+1)}
    (s : Shape A n m) (hr : Balanced A m R) :
    Compute.classify k m (write (erase A R)) = answer (compute s) := by
  cases n with
  | zero => have := s.size; omega
  | succ n =>
    rw [classify_write (hr.shape s)]
    exact congrArg answer (hr.compute_eq s).symm

theorem classify_rows {l : Partitions} (v : ValidInput (k+1) m l)
    {R : Fin l.length → Fin (k+1)} (hr : Balanced (rows (k+1) l) m R) :
    Compute.classify k m (write (erase (rows (k+1) l) R)) = Compute.classify (k+1) m l := by
  rw [classify_valid v]
  exact classify_erase ((validInput_iff ..).mp v).2 hr

end ThreePlane.Exchange.Simplify.Common
