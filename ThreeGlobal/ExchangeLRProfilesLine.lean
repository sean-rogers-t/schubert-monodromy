module

public import ThreeGlobal.ExchangeLRJointBasis
public import ThreeGlobal.ExchangeGeneric
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Order.Filter.Cofinite

/-! Openness of a fixed-kernel condition on a pencil, by the finite spectrum. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

theorem pencil {V W : Type} [AddCommGroup V] [Module L V] [AddCommGroup W]
    [Module L W] [FiniteDimensional L W] (f g : V →ₗ[L] W)
    (le : LinearMap.ker f ≤ LinearMap.ker g) :
    ∀ᶠ t : L in cofinite, ∀ x, g x + t • f x = 0 → f x = 0 := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let T := g.comp (s.comp l)
  have ev (x : V) : T (f x) = g x := by
    have eq : l (f x) = f.rangeRestrict x := DFunLike.congr_fun hl (f.rangeRestrict x)
    have ker : s (l (f x)) - x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub,eq,sub_eq_zero]
      exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))
    exact sub_eq_zero.mp (by simpa only [T,LinearMap.comp_apply,LinearMap.mem_ker,map_sub] using le ker)
  filter_upwards [(Module.End.finite_hasEigenvalue (-T)).eventually_cofinite_notMem] with t ht x h
  by_contra ne
  apply ht
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := f x) ⟨by
    rw [Module.End.mem_eigenspace_iff,LinearMap.neg_apply,ev,neg_eq_iff_add_eq_zero]
    exact h,ne⟩

def arrows (M : Motions ι n L) := unpack (fun t : Entry ι n => M t.1 t.2.1 t.2.2)
omit [Field L] in
theorem mat (M : Motions ι n L) (b) : matrixOf (arrows M) b = M b := by
  rcases b with ⟨i,_|j⟩ <;> rfl

def moves (C : System ι n L) : Submodule L (Motions ι n L) :=
  Submodule.pi Set.univ (fun b => C (armSource b) (armTarget b))

def guards (C : System ι n L) : Submodule L (Changes ι n L) :=
  Submodule.pi Set.univ (fun v => C v v)

def single (H : Packet ι n L) : System ι n L := fun u v => stable (H u) (H v)

def clear (M : Motions ι n L) (H : Packet ι n L) : Prop :=
  ∀ X, delta (arrows M) X ∈ moves (single H) → X ∈ guards (single H)

theorem lift_guard {M : Motions ι n L} (h : M ∈ moves (single X)) (Z : Changes ι n L)
    (hz : Z ∈ guards (single X)) : delta (arrows M) Z ∈ moves (single X) := by
  have keep : preserved (arrows M) X := fun b => by
    rw [mat]
    exact h b (Set.mem_univ _)
  exact fun b _ => preserves_change keep keep Z (fun v => hz v (Set.mem_univ _)) b

theorem pencil_clear [Fintype ι] {M N : Motions ι n L} (h : clear M X)
    (hN : N ∈ moves (single X)) : ∀ᶠ t : L in cofinite, clear (N + t • M) X := by
  let q := (moves (single X)).mkQ
  have le : LinearMap.ker (q.comp (delta (arrows M))) ≤
      LinearMap.ker (q.comp (delta (arrows N))) := by
    intro z hz
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact lift_guard hN z (h z ((Submodule.Quotient.mk_eq_zero _).mp hz))
  filter_upwards [pencil _ _ le] with t ht z hz
  apply h z
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply ht z
  have eq : delta (arrows (N + t • M)) z = delta (arrows N) z + t • delta (arrows M) z := by
    funext b
    simp only [delta,LinearMap.coe_mk,AddHom.coe_mk,deltaAt,mat,Pi.add_apply,Pi.smul_apply,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    abel
  rw [eq] at hz
  simpa only [LinearMap.comp_apply,map_add,map_smul] using
    (show q _ = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz)

end ThreePlane.Compute.LR.Profiles
