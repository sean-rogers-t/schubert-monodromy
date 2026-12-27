module

public import ThreeGlobal.RankObstructionSchur

/-!
# The isotropic ray in the star obstruction

Pairwise perpendicular Schur images without open orbits can only lie
on a common isotropic ray. This uses positivity on the hyperplane
whose central coordinate vanishes.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable [Fintype ι]

private theorem mult_left (k : ℕ) (x y : VectorZ ι n) :
    euler (k • x) y = k * euler x y := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, add_left, ih, Nat.cast_succ, add_mul, one_mul]

private theorem mult_right (k : ℕ) (x y : VectorZ ι n) :
    euler x (k • y) = k * euler x y := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, add_right, ih, Nat.cast_succ, add_mul, one_mul]

theorem Live.center (ha : Live a) (e : euler (asInt a) (asInt a) ≤ 0) : 1 < a none := by
  by_contra! h
  obtain ⟨v,hv⟩ := ha
  have z := congrFun (euler_gap _ e (by simp [asInt]) (by simpa [asInt] using h)) v
  simp only [asInt,Pi.zero_apply, Nat.cast_eq_zero] at z
  omega

theorem common_ray (ha : Live a) (hb : Live b)
    (aa : euler (asInt a) (asInt a) ≤ 0) (bb : euler (asInt b) (asInt b) ≤ 0)
    (ab : euler (asInt a) (asInt b) = 0) (ba : euler (asInt b) (asInt a) = 0) :
    euler (asInt a) (asInt a) = 0 ∧ euler (asInt b) (asInt b) = 0 ∧
      b none • a = a none • b := by
  let u := b none • asInt a - a none • asInt b
  have hq : euler u u ≤ 0 := by
    simp only [u, sub_left, sub_right, mult_left, mult_right, ab, ba, mul_zero, sub_zero,
      zero_sub, mul_neg, sub_neg_eq_add]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) aa))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) bb))
  have hc : u none = 0 := by simp [u, asInt, nsmul_eq_mul, mul_comm]
  have e := sub_eq_zero.mp (euler_gap u hq (by rw [hc]; decide) (by rw [hc]; decide))
  refine ⟨?_,?_,?_⟩
  · have he := congrArg (fun x => euler x (asInt a)) e
    simp only [mult_left, ba, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by
      exact_mod_cast (Nat.zero_lt_of_lt (hb.center bb)).ne')
  · have he := congrArg (fun x => euler x (asInt b)) e.symm
    simp only [mult_left, ab, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by
      exact_mod_cast (Nat.zero_lt_of_lt (ha.center aa)).ne')
  · funext v
    have eq := congrFun e v
    simp only [Pi.smul_apply, asInt, nsmul_eq_mul, Nat.cast_id] at eq ⊢
    exact_mod_cast eq

def AllNonrigid (M : Family a L) : Prop :=
  ∀ {d : ArmVertex ι n → ℕ} {P : Family d L}, Image M P → Live d → ¬Rigid P

variable [IsAlgClosed L] {M : Family a L} {N : Family b L}

theorem schur_ray (ha : Live a) (hb : Live b) (hm : AllNonrigid M) (hn : AllNonrigid N)
    (hmn : Perp M N) (hnm : Perp N M) :
    ∃ (p q : ArmVertex ι n → ℕ) (P : Family p L) (Q : Family q L),
      Live p ∧ Live q ∧ Nonempty (Image M P) ∧ Nonempty (Image N Q) ∧
      Schur P ∧ Schur Q ∧ Perp P Q ∧ Perp Q P ∧
      euler (asInt p) (asInt p) = 0 ∧ euler (asInt q) (asInt q) = 0 ∧
      q none • p = p none • q := by
  obtain ⟨p,P,hp,⟨i⟩,sp⟩ := schur_image M ha
  obtain ⟨q,Q,hq,⟨j⟩,sq⟩ := schur_image N hb
  have pq := (hmn.image_left i).image_right j
  have qp := (hnm.image_left j).image_right i
  exact ⟨p,q,P,Q,hp,hq,⟨i⟩,⟨j⟩,sp,sq,pq,qp,
    common_ray hp hq (sp.nonpos hp (hm i hp)) (sq.nonpos hq (hn j hq)) pq.euler_eq qp.euler_eq⟩

end ThreePlane.Exchange.Obstruction
