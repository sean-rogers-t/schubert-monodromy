module

public import ThreeGlobal.ExchangeSimplifyParameters
public import ThreeGlobal.ExchangePieriProjective

/-!
# Existence, uniqueness, and rationality of the normalized common vector

The dimension inequality gives a vector. The independence calculation
rules out any nonzero common vector having a zero coordinate, hence gives
uniqueness after normalizing coordinate zero to one. All coordinate
changes are fixed by automorphisms fixing the original entries.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Simplify.Common

open ThreePlane.Frame ThreePlane.Compute Realize Realize.Spread Module Submodule

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {p : ι → Fin (n+1)} {x : Short L ι (n+1) (n+1)} {w : Fin (n+1) → L}
  {c : Coeff L p} {a : Fin (n+1)} {g : ι → Frame L (Fin (n+1))}

def Presents (x : Short L ι (n+1) (n+1)) (g : ι → Frame L (Fin (n+1))) : Prop :=
  ∀ i t (ht : t ≤ n+1), flag (g i) t = (columnPrefix x i ht).mulVecLin.range

def InSteps (g : ι → Frame L (Fin (n+1))) (p : ι → Fin (n+1)) (w : Fin (n+1) → L) : Prop :=
  ∀ i, w ∈ flag (g i) ((p i).val + 1)

theorem inSteps_iff (gx : Presents x g) :
    InSteps g p w ↔ ∃ c : Coeff L p, Represents x w c := by
  constructor
  · intro mem
    have aux (i) : ∃ z : Slots p i → L, (columnPrefix x i (p i).isLt).mulVecLin z = w := by
      have h := mem i
      rw [gx i _ (p i).isLt] at h
      exact h
    choose c hc using aux
    exact ⟨c,fun i r => congrFun (hc i) r⟩
  rintro ⟨c,rep⟩ i
  rw [gx i _ (p i).isLt]
  exact ⟨c i,funext (rep i)⟩

theorem Represents.unique {c' : Coeff L p} (rep : Represents x w c) (rep' : Represents x w c')
    (gx : Presents x g) : c = c' := by
  funext i
  let f := (columnPrefix x i (p i).isLt).mulVecLin
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have d := f.finrank_range_add_finrank_ker
    dsimp only [f] at d ⊢
    rw [← gx i _ (p i).isLt,flag_dim,finrank_pi,Fintype.card_fin] at d
    omega
  exact inj (show f (c i) = f (c' i) from (funext (rep i)).trans (funext (rep' i)).symm)

theorem Represents.scale (rep : Represents x w c) (s : L) :
    Represents x (s • w) (fun i j => c i j * s : Coeff L p) := by
  intro i r
  simp only [← mul_assoc,← Finset.sum_mul,rep i r,Pi.smul_apply,smul_eq_mul,mul_comm s]

theorem Represents.conjugate (rep : Represents x w c) {τ : L ≃ₐ[K] L} (fix : Fixes τ x) :
    Represents x (τ ∘ w) (fun i j => τ (c i j) : Coeff L p) := by
  intro i r
  simpa only [map_sum,map_mul,fix _,Function.comp_apply] using congrArg τ (rep i r)

variable [Fintype ι]

theorem Represents.nonzero (rep : Represents x w c) (free : AlgebraicIndependent K x)
    (tot : Total p) (one : w a = 1) : (∀ i j, c i j ≠ 0) ∧ ∀ r, w r ≠ 0 := by
  have ex (i) : ∃ j, c i j ≠ 0 := by
    by_contra! bad
    have h := rep i a
    simp only [bad,mul_zero,Finset.sum_const_zero,one] at h
    exact zero_ne_one h
  choose b nz using ex
  have h := record_free free tot rep one nz
  refine ⟨fun i j => h.ne_zero (.inr (.inr (.inr ⟨i,j⟩))),fun r => ?_⟩
  by_cases eq : r = a
  · rw [eq,one]; exact one_ne_zero
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
  exact h.ne_zero (.inr (.inr (.inl j)))

theorem InSteps.nonzero (mem : InSteps g p w) (gx : Presents x g)
    (free : AlgebraicIndependent K x) (tot : Total p) (nz : w ≠ 0) (r) : w r ≠ 0 := by
  obtain ⟨c,rep⟩ := (inSteps_iff gx).mp mem
  obtain ⟨u,hu⟩ := Function.ne_iff.mp nz
  change w u ≠ 0 at hu
  have one : ((w u)⁻¹ • w) u = 1 := inv_mul_cancel₀ hu
  have ne := ((rep.scale _).nonzero free tot one).2 r
  intro bad
  exact ne (by rw [Pi.smul_apply,bad,smul_zero])

theorem InSteps.unique {v : Fin (n+1) → L} (mem : InSteps g p w) (mem' : InSteps g p v)
    (gx : Presents x g) (free : AlgebraicIndependent K x) (tot : Total p) (eq : w 0 = v 0) :
    w = v := by
  have sub : InSteps g p (w-v) := fun i => sub_mem (mem i) (mem' i)
  by_contra ne
  exact sub.nonzero gx free tot (sub_ne_zero.mpr ne) 0 (sub_eq_zero.mpr eq)

structure Direction (x : Short L ι (n+1) (n+1)) (p : ι → Fin (n+1)) where
  v : Fin (n+1) → L
  coeff : Coeff L p
  one : v 0 = 1
  rep : Represents x v coeff

theorem direction (gx : Presents x g) (free : AlgebraicIndependent K x) (tot : Total p) :
    Nonempty (Direction x p) := by
  let A := fun i => flag (g i) ((p i).val + 1)
  have d := Pieri.ambient_bound A (fun i => n - (p i).val)
    (fun i => by dsimp only [A]; rw [flag_dim]; omega)
  have nz : Finset.univ.inf A ≠ ⊥ := by
    intro e
    rw [e,finrank_bot,show ∑ i, (n - (p i).val) = n from tot] at d
    omega
  obtain ⟨w,mem,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have hw : InSteps g p w := fun i => (show Finset.univ.inf A ≤ A i from
    Finset.inf_le (Finset.mem_univ i)) mem
  have unit := hw.nonzero gx free tot ne 0
  obtain ⟨c,rep⟩ := (inSteps_iff gx).mp hw
  exact ⟨_,_,inv_mul_cancel₀ unit,rep.scale _⟩

def final (p : ι → Fin (n+1)) (i : ι) : Slots p i := Fin.last _

abbrev Direction.data (D : Direction x p) := record x D.v D.coeff 0 (final p)

theorem Direction.free (D : Direction x p) (free : AlgebraicIndependent K x) (tot : Total p) :
    AlgebraicIndependent K D.data :=
  record_free free tot D.rep D.one (fun i => (D.rep.nonzero free tot D.one).1 i _)

theorem Direction.fixed (D : Direction x p) (gx : Presents x g)
    (free : AlgebraicIndependent K x) (tot : Total p) {τ : L ≃ₐ[K] L} (fix : Fixes τ x) :
    ∀ r, τ (D.v r) = D.v r := by
  have mem : InSteps g p D.v := (inSteps_iff gx).mpr ⟨_,D.rep⟩
  have mem' : InSteps g p (τ ∘ D.v) := (inSteps_iff gx).mpr ⟨_,D.rep.conjugate fix⟩
  exact congrFun (mem'.unique mem gx free tot (by rw [Function.comp_apply,D.one,map_one]))

theorem Direction.fixes (D : Direction x p) (gx : Presents x g) (free : AlgebraicIndependent K x)
    (tot : Total p) (τ : L ≃ₐ[K] L) : Fixes τ D.data ↔ Fixes τ x := by
  constructor
  · intro fix i
    exact fixed_adjoin τ fix (recover K D.rep D.one (fun i => (D.rep.nonzero free tot D.one).1 i _) i)
  intro fix
  have e : τ ∘ D.v = D.v := funext (D.fixed gx free tot fix)
  have other := D.rep.conjugate fix
  rw [e] at other
  have eq := other.unique D.rep gx
  rintro (⟨i,j,r⟩|⟨i,j⟩|r|⟨i,j⟩)
  · simp only [data,record,Sum.elim_inl,map_sub,map_mul,fix _,D.fixed gx free tot fix]
  · exact fix _
  · exact D.fixed gx free tot fix _
  exact congrFun (congrFun eq i) j

end ThreePlane.Exchange.Simplify.Common
