module

public import ThreeGlobal.ExchangeObserveBase
public import ThreeGlobal.BranchIncidence

/-!
# Changing one vertex frame on the rank incidence

Keep the second family formal. A point with principal relation ideal
and vanishing after changes of frame yields scalar covariance over the
constant field. Inverse substitutions make the multiplier a unit.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.FrameLaw

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block CutField

variable {K L E R S ι J T : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {h z : ArmVertex ι n → ℕ}

def tuple (e : J ≃ Block.Index h ⊕ T) (H : Family h R) (y : T → R) : J → R :=
  Sum.elim (values H) y ∘ e

def read (e : J ≃ Block.Index h ⊕ T) (x : J → R) : Family h R :=
  fun b => Matrix.of fun i j => x (e.symm (.inl ⟨b,i,j⟩))

def other (e : J ≃ Block.Index h ⊕ T) (x : J → R) : T → R :=
  fun t => x (e.symm (.inr t))

theorem read_tuple (e : J ≃ Block.Index h ⊕ T) (H : Family h R) (y : T → R) :
    read e (tuple e H y) = H := by
  funext b
  ext i j
  simp [read,tuple,values]

theorem other_tuple (e : J ≃ Block.Index h ⊕ T) (H : Family h R) (y : T → R) :
    other e (tuple e H y) = y := by
  funext t
  simp [other,tuple]

theorem tuple_read (e : J ≃ Block.Index h ⊕ T) (x : J → R) :
    tuple e (read e x) (other e x) = x := by
  funext j
  obtain ⟨u,rfl⟩ := e.symm.surjective j
  cases u <;> simp [tuple,read,values,other]

variable [CommRing R] [CommRing S]

def move (A B : VertexMaps h h R) (M : Family h R) : Family h R :=
  fun a => A (armTarget a) * M a * B (armSource a)

theorem move_map (i : R →+* S) (A B : VertexMaps h h R) (M : Family h R) :
    (fun a => (move A B M a).map i) = move
      (fun v => (A v).map i) (fun v => (B v).map i) (fun a => (M a).map i) := by
  funext a
  simp only [move,Matrix.map_mul]

theorem move_move (A B C D : VertexMaps h h R) (M : Family h R) :
    move A B (move C D M) = move (A*C) (D*B) M := by
  funext a
  simp only [move,Pi.mul_apply,Matrix.mul_assoc]

theorem move_one (M : Family h R) : move 1 1 M = M := by
  funext a
  simp [move]

def Good (A : VertexMaps h h K) : Prop := ∀ v, (A v).det ≠ 0

variable {A B : VertexMaps h h K}

theorem Good.inv (ha : Good A) : Good A⁻¹ := by
  intro v
  rw [Pi.inv_apply,det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero (ha v)

theorem Good.mul (ha : Good A) (hb : Good B) : Good (A*B) := by
  intro v
  rw [Pi.mul_apply,det_mul]
  exact mul_ne_zero (ha v) (hb v)

theorem Good.left (ha : Good A) : A⁻¹*A = 1 := by
  funext v
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ha v))

theorem Good.right (ha : Good A) : A*A⁻¹ = 1 := by
  funext v
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ha v))

theorem Good.twice (ha : Good A) : A⁻¹⁻¹ = A := by
  funext v
  exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ha v))

theorem inv_prod (A B : VertexMaps h h K) : (A*B)⁻¹ = B⁻¹*A⁻¹ := by
  funext v
  exact Matrix.mul_inv_rev _ _

def change (e : J ≃ Block.Index h ⊕ T) (A : VertexMaps h h K) :
    MvPolynomial J K →ₐ[K] MvPolynomial J K :=
  aeval (tuple e (move (fun v => (A v).map C) (fun v => (A⁻¹ v).map C)
    (read e X)) (other e X))

theorem at_change (e : J ≃ Block.Index h ⊕ T) (A : VertexMaps h h K) (p : MvPolynomial J K)
    (x : J → E) :
    aeval x (change e A p) = aeval (tuple e (move
      (fun v => (A v).map (algebraMap K E)) (fun v => (A⁻¹ v).map (algebraMap K E))
      (read e x)) (other e x)) p := by
  rw [change,comp_aeval_apply]
  suffices eq : ∀ (M : Family h (MvPolynomial J K)) (y : T → MvPolynomial J K),
      (fun j => aeval x (tuple e M y j)) =
        tuple e (fun a => (M a).map (aeval (R := K) x).toRingHom) (aeval x ∘ y) by
    rw [eq,move_map]
    have cm (m : ℕ) (D : Matrix (Fin m) (Fin m) K) :
        (D.map C).map (aeval (R := K) x).toRingHom = D.map (algebraMap K E) :=
      Matrix.ext fun _ _ => aeval_C (R := K) x _
    have rx : (fun a => (read e X a).map (aeval (R := K) x).toRingHom) = read e x := by
      funext a
      exact Matrix.ext fun _ _ => aeval_X (R := K) x _
    have ox : aeval (R := K) x ∘ other e X = other e x := funext fun _ => aeval_X (R := K) x _
    simp only [cm,rx,ox]
  intro M y
  funext j
  simp only [tuple,Function.comp_apply]
  cases e j <;> rfl

theorem eval_change (e : J ≃ Block.Index h ⊕ T) (A : VertexMaps h h K) (p : MvPolynomial J K)
    (M : Family h K) (y : T → K) :
    eval (tuple e M y) (change e A p) = eval (tuple e (move A A⁻¹ M) y) p := by
  rw [← aeval_eq_eval,at_change,read_tuple,other_tuple,aeval_eq_eval]
  rfl


variable {e : J ≃ Block.Index h ⊕ T} {p : MvPolynomial J K}

theorem change_mul [Infinite K] (e : J ≃ Block.Index h ⊕ T) (A B : VertexMaps h h K)
    (p : MvPolynomial J K) :
    change e B (change e A p) = change e (A*B) p := by
  apply MvPolynomial.funext
  intro x
  have key (M : Family h K) (y : T → K) :
      eval (tuple e M y) (change e B (change e A p)) =
        eval (tuple e M y) (change e (A*B) p) := by
    rw [eval_change,eval_change,eval_change,move_move,inv_prod]
  simpa only [tuple_read] using key (read e x) (other e x)

theorem change_one [Infinite K] (e : J ≃ Block.Index h ⊕ T) (p : MvPolynomial J K) :
    change e (1 : VertexMaps h h K) p = p := by
  apply MvPolynomial.funext
  intro x
  have u : (1 : VertexMaps h h K)⁻¹ = 1 := by funext v; simp
  simpa only [tuple_read,u,move_one] using eval_change e (1 : VertexMaps h h K) p
    (read e x) (other e x)

/-- A nonzero equation stable under constant frame changes, up to divisibility. -/
structure Stable (e : J ≃ Block.Index h ⊕ T) (p : MvPolynomial J K) : Prop where
  ne : p ≠ 0
  dvd : ∀ A : VertexMaps h h K, Good A → p ∣ change e A p

theorem stable_of_point {M : Family h E} {y : T → E} (np : p ≠ 0)
    (ker : entryIdeal K (tuple e M y) = Ideal.span {p})
    (van : ∀ U V : VertexMaps h h E, V*U = 1 → U*V = 1 →
      aeval (tuple e (move U V M) y) p = 0) :
    Stable e p := by
  refine ⟨np,fun A ha => ?_⟩
  rw [← Ideal.mem_span_singleton,← ker]
  change aeval (tuple e M y) (change e A p) = 0
  rw [at_change,read_tuple,other_tuple]
  apply van <;> funext v <;> rw [Pi.mul_apply,← Matrix.map_mul]
  · rw [show A⁻¹ v * A v = 1 from congrFun ha.left v,Matrix.map_one _ (map_zero _) (map_one _),Pi.one_apply]
  rw [show A v * A⁻¹ v = 1 from congrFun ha.right v,Matrix.map_one _ (map_zero _) (map_one _),Pi.one_apply]

variable [Infinite K]

theorem Stable.scalar (s : Stable e p) (ha : Good A) :
    ∃ a : K, a ≠ 0 ∧ change e A p = C a * p := by
  obtain ⟨q,hq⟩ := s.dvd A ha
  obtain ⟨r,hr⟩ := s.dvd A⁻¹ ha.inv
  have eq := change_mul e A⁻¹ A p
  rw [hr,map_mul,hq,ha.left,change_one,mul_assoc] at eq
  have uq : IsUnit q := IsUnit.of_mul_eq_one (change e A r)
    (mul_left_cancel₀ s.ne (eq.trans (mul_one p).symm))
  obtain ⟨c,hc,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp uq
  exact ⟨c,hc.ne_zero,hq.trans (mul_comm _ _)⟩

theorem Stable.character (s : Stable e p) :
    ∃ χ : VertexMaps h h K → K,
      (∀ A, Good A → χ A ≠ 0) ∧
      (∀ A B, Good A → Good B → χ (A*B) = χ A * χ B) ∧
      ∀ A, Good A → change e A p = C (χ A) * p := by
  classical
  choose! χ hn hp using fun (A : VertexMaps h h K) (ha : Good A) => s.scalar ha
  refine ⟨χ,hn,?_,hp⟩
  intro A B ha hb
  have eq := change_mul e A B p
  have hc : change e B (C (χ A)) = C (χ A) := (change e B).commutes _
  rw [hp _ (ha.mul hb),hp _ ha,map_mul,hc,hp _ hb,← mul_assoc,← map_mul] at eq
  exact C_injective _ _ (mul_right_cancel₀ s.ne eq.symm)

end ThreePlane.Exchange.Branch.FrameLaw
