module

public import ThreeGlobal.ExchangeObserveDifferential
public import ThreeGlobal.ExchangeObserveWeight

/-!
# The projective differential vanishes on orbit directions
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ} [Fintype ι]

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

open MvPolynomial

variable {y : T → L} [Fintype J] [Infinite L]

namespace reading

omit [Fintype ι] in
/-- If two lines through the same family give proportional coefficients
off finitely many parameters, their difference passes the derivative
test at any zero of the associated nonzero polynomial. -/
theorem equal {W : Family a L}
    (nz : plug K e (values M) p ≠ 0) (hy : eval y (plug K e (values M) p) = 0)
    {D : Polynomial L} (hD : D ≠ 0)
    (h : ∀ t : L, D.eval t ≠ 0 → ∃ c : L,
      plug K e (values (M + t • W)) p = C c * plug K e (values (M + t • Z)) p) :
    reading e p M y W = reading e p M y Z := by
  obtain ⟨u,hu⟩ := not_forall.mp (show ¬∀ u, eval u (plug K e (values M) p) = 0 from
    fun z => nz (MvPolynomial.funext fun u => by rw [z,map_zero]))
  obtain ⟨f,hf,df⟩ := line e p M W y
  obtain ⟨g,hg,dg⟩ := line e p M Z y
  obtain ⟨a',ha,_⟩ := line e p M W u
  obtain ⟨b',hb,_⟩ := line e p M Z u
  have eq : f * b' = g * a' := by
    apply mul_left_cancel₀ hD
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul]
    by_cases z : D.eval t = 0
    · rw [z,zero_mul,zero_mul]
    obtain ⟨c,hc⟩ := h t z
    rw [hf,hb,hg,ha,hc,map_mul,map_mul,eval_C,eval_C]
    ring
  have same := congrArg (fun P => Polynomial.eval 0 (Polynomial.derivative P)) eq
  simp only [Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    df,dg,hf,hg,ha,hb,zero_smul,add_zero,hy,zero_mul,add_zero] at same
  exact mul_right_cancel₀ hu same

end reading

namespace Covariant

omit [Fintype J] [Infinite L] in
private theorem det_line (X : VertexMaps a a L) :
    ∃ D : Polynomial L, D ≠ 0 ∧ ∀ t : L, D.eval t ≠ 0 →
      ∀ v, (1 + t • X v).det ≠ 0 := by
  let A : VertexMaps a a (Polynomial L) := fun v => Matrix.of fun i j =>
    Polynomial.C ((1 : VertexMaps a a L) v i j) + Polynomial.X * Polynomial.C (X v i j)
  let D : Polynomial L := ∏ v, (A v).det
  have evalD (t : L) : D.eval t = ∏ v, (1 + t • X v).det := by
    let ρ := Polynomial.evalRingHom t
    change ρ (∏ v, (A v).det) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    change ρ (Polynomial.C ((1 : VertexMaps a a L) v i j) +
      Polynomial.X * Polynomial.C (X v i j)) = _
    rw [map_add,map_mul,show ∀ c, ρ (Polynomial.C c) = c from fun _ => Polynomial.eval_C,
      show ρ Polynomial.X = t from Polynomial.eval_X,
      show ρ (Polynomial.C (X v i j)) = _ from Polynomial.eval_C]
    rfl
  refine ⟨D,?_,fun t ht v => ?_⟩
  · intro eq
    have h := evalD 0
    simp [eq] at h
  intro z
  exact ht ((evalD t).trans (Finset.prod_eq_zero (Finset.mem_univ v) z))

/-- Compare the two polynomial lines obtained by multiplying target
and source separately by `1 + t X`. No inverse matrix is differentiated. -/
theorem orbit (h : Covariant L e p σ) (nz : plug K e (values M) p ≠ 0)
    (hy : eval y (plug K e (values M) p) = 0) (X : VertexMaps a a L) :
    reading e p M y (delta M M X) = 0 := by
  let W : Family a L := fun b => X (armTarget b) * M b
  let Z : Family a L := fun b => M b * X (armSource b)
  change reading e p M y (W-Z) = 0
  rw [map_sub,sub_eq_zero]
  obtain ⟨D,nD,hD⟩ := det_line X
  apply reading.equal nz hy nD
  intro t ht
  have u : Intertwines (M+t • Z) (M+t • W) (fun v => 1 + t • X v) := by
    intro b
    change _ * (M b + t • (M b * X (armSource b))) =
      (M b + t • (X (armTarget b) * M b)) * _
    have l : M b + t • (M b * X (armSource b)) = M b * (1+t • X (armSource b)) := by
      rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    have r : M b + t • (X (armTarget b) * M b) = (1+t • X (armTarget b)) * M b := by
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
    rw [l,r,Matrix.mul_assoc]
  exact ⟨_,h _ _ _ (hD t ht) u⟩

end Covariant

end ThreePlane.Exchange.Obstruction
