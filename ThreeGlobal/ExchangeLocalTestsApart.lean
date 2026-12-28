module

public import ThreeGlobal.ExchangeLocalTests

/-!
# One exceptional edge in a constant-distance clique

The first two vertices have prescribed distance r from each other.
All other pairs have distance h. The query uses exactly t+2 vertices.
At t = 0 this is just an attained-distance test, independently of h.
-/

@[expose] public section
namespace ThreePlane.Compute.LocalTests

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Place
open ThreePlane.Duality Encodable

/-- Use one comparison per unordered pair, distinguishing vertices zero and one. -/
def apartRequirements (h r t : ℕ) : List (Requirement (t+2)) :=
  (0,Fin.succ 0,.equal r) ::
    (((sortedUniv (Fin t)).map fun i => (0,i.succ.succ,Comparison.equal h)) ++
     ((sortedUniv (Fin t)).map fun i => (Fin.succ 0,i.succ.succ,Comparison.equal h)) ++
     ((clique h t).map fun z => (z.1.succ.succ,z.2.1.succ.succ,z.2.2)))

theorem apartRequirements_iff {Ω : Type} (d : Ω → Ω → ℕ) (symm : ∀ x y, d x y = d y x)
    (h r t : ℕ) :
    (∃ g : Fin (t+2) → Ω, ∀ e ∈ apartRequirements h r t,
      e.2.2.Accepts (d (g e.1) (g e.2.1))) ↔
    ∃ x y : Ω, ∃ f : Fin t → Ω, d x y = r ∧
      (∀ i, d x (f i) = h) ∧ (∀ i, d y (f i) = h) ∧
      ∀ i l, i ≠ l → d (f i) (f l) = h := by
  simp only [apartRequirements,clique,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,List.mem_filter,mem_sortedUniv,true_and,true_implies,
    decide_eq_true_eq,Comparison.Accepts,and_assoc]
  constructor
  · rintro ⟨g,xy,xs,ys,es⟩
    refine ⟨g 0,g (Fin.succ 0),fun i => g i.succ.succ,xy,xs,ys,fun i l ne => ?_⟩
    rcases lt_or_gt_of_ne ne with il|li
    · exact es (i,l) il
    exact (symm _ _).trans (es (l,i) li)
  rintro ⟨x,y,f,xy,xs,ys,es⟩
  refine ⟨Fin.cons x (Fin.cons y f),xy,xs,ys,fun z lt => ?_⟩
  exact es z.1 z.2 (ne_of_lt lt)

variable {ι : Type} [Fintype ι] [Encodable ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

def apart (n m : ℕ) (a : ι → Fin k → ℕ) (h r t : ℕ) : Bool :=
  feasible n m a (t+2) (apartRequirements h r t)

theorem apart_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (h r t : ℕ) :
    apart n m a h r t = true ↔
      ∃ x y : ↥(solutions (geometricCell K ι n) a m),
      ∃ f : Fin t → ↥(solutions (geometricCell K ι n) a m), k - (profile x y).1 = r ∧
        (∀ i, k - (profile x (f i)).1 = h) ∧
        (∀ i, k - (profile y (f i)).1 = h) ∧
        ∀ i l, i ≠ l → k - (profile (f i) (f l)).1 = h := by
  rw [apart,feasible_iff K s]
  refine apartRequirements_iff
    (fun x y : ↥(solutions (geometricCell K ι n) a m) => k - (profile x y).1) ?_ h r t
  intro x y
  change k - finrank _ ↥(x.val ⊓ y.val) = k - finrank _ ↥(y.val ⊓ x.val)
  rw [inf_comm]

end ThreePlane.Compute.LocalTests
