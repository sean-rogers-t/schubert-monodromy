module

public import ThreeGlobal.ExchangeEliminateProject
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Bounding the number of points from the projected formulas

For each coordinate eliminate all the others. A one-variable Boolean
combination is constant outside the zeros of its nonzero atoms. If the
original locus is finite, its projection must lie among those zeros.
Multiplying the bounds gives an explicit cap. Finiteness is used in
the proof alone, never queried by the implementation.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial QF
variable {T σ E : Type} [DecidableEq σ] [Field E]

def mass (i : σ) : QF T σ → ℕ
  | .truth | .falsity => 0
  | .eq0 t | .ne0 t => bound i t
  | .and p q | .or p q => mass i p + mass i q

variable (i : σ) (x : T → E) (y : σ → E)

omit [DecidableEq σ] in
private theorem single (p : E[X]) :
    ∃ h : E[X], h ≠ 0 ∧ h.natDegree ≤ p.natDegree ∧
      ∀ z w : E, h.eval z ≠ 0 → h.eval w ≠ 0 → (p.eval z = 0 ↔ p.eval w = 0) := by
  by_cases e : p = 0
  · exact ⟨1,one_ne_zero,by simp,by simp [e]⟩
  exact ⟨p,e,le_rfl,fun _ _ a b => iff_of_false a b⟩

theorem exceptions (p : QF T σ) :
    ∃ h : E[X], h ≠ 0 ∧ h.natDegree ≤ mass i p ∧
      ∀ z w : E, h.eval z ≠ 0 → h.eval w ≠ 0 →
        (Holds x (put i z y) p ↔ Holds x (put i w y) p) := by
  induction p with
  | truth | falsity => exact ⟨1,one_ne_zero,by simp,by simp⟩
  | eq0 t | ne0 t =>
    obtain ⟨h,a,b,e⟩ := single (view i x y t)
    refine ⟨h,a,b.trans (deg_view ..),fun z w u v => ?_⟩
    first | simpa only [Holds,eval_view] using e z w u v
          | simpa only [Holds,eval_view,ne_eq] using not_congr (e z w u v)
  | and p q ih jh | or p q ih jh =>
    obtain ⟨h,a,b,e⟩ := ih
    obtain ⟨g,u,v,w⟩ := jh
    refine ⟨h*g,mul_ne_zero a u,natDegree_mul_le.trans (Nat.add_le_add b v),?_⟩
    intro z t hz ht
    rw [eval_mul,mul_ne_zero_iff] at hz ht
    simp only [Holds,e z t hz.1 ht.1,w z t hz.2 ht.2]

variable [Fintype σ] [Encodable σ] [IsAlgClosed E] [CharZero E]

def rest (i : σ) := (Encodable.sortedUniv σ).filter (· != i)

def box (p : QF T σ) : ℕ := ∏ j : σ, mass j (reduce (rest j) p)

theorem image_iff (p : QF T σ) (z : E) :
    Holds x (put i z y) (reduce (rest i) p) ↔
      z ∈ (fun w => w i) '' {w : σ → E | Holds x w p} := by
  rw [reduce_iff]
  simp only [rest, List.mem_filter,Encodable.mem_sortedUniv,true_and,bne_iff_ne,
    not_not,put,Set.mem_image,Set.mem_ofPred_eq]
  simp [and_comm]

theorem finite_projection (p : QF T σ) (fin : {w : σ → E | Holds x w p}.Finite) :
    ∃ s : Finset E, s.card ≤ mass i (reduce (rest i) p) ∧
      ∀ w, Holds x w p → w i ∈ s := by
  classical
  obtain ⟨h,nz,bd,hg⟩ := exceptions i x (fun _ => 0) (reduce (rest i) p)
  let B := h.roots.toFinset
  have im := fin.image (fun w => w i)
  obtain ⟨t,_,ht⟩ := Set.infinite_univ.exists_notMem_finite (im.union B.finite_toSet)
  have nm : h.eval t ≠ 0 := fun e => ht (.inr (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr e)))
  refine ⟨B,(Multiset.toFinset_card_le _).trans ((card_roots' h).trans bd),?_⟩
  intro w hw
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots nz).mpr
  by_contra hn
  apply ht
  left
  rw [← image_iff i x (fun _ => 0)]
  apply (hg (w i) t hn nm).mp
  rw [image_iff]
  exact ⟨w,hw,rfl⟩

theorem box_bound (p : QF T σ) (fin : {w : σ → E | Holds x w p}.Finite) :
    Nat.card {w : σ → E // Holds x w p} ≤ box p := by
  classical
  choose s b h using fun j => finite_projection j x p fin
  let e : {w : σ → E // Holds x w p} → ∀ j, ↥(s j) :=
    fun w j => ⟨w.val j,h j w.val w.property⟩
  have inj : Function.Injective e := by
    intro a c he
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  refine (Nat.card_le_card_of_injective e inj).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_coe]
  exact Finset.prod_le_prod (fun j _ => b j)

end ThreePlane.Compute.Eliminate
