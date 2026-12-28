module

public import ThreeGlobal.ExchangeLRProductPart
public import ThreeGlobal.ExchangeLROppositeTriple
public import ThreeGlobal.ExchangeAlgorithmWrapLabels
public import ThreeGlobal.ExchangeConstantsFlags

/-!
# Arbitrary products from factorization and the three-label rule

The coefficient at a partition is obtained by adding its complementary
partition and taking the top degree. Separating off the first factor or
the first pair gives the two multiplication identities. The four-label
case gives associativity of the binary structure constants.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {k m : ℕ}

theorem top_perm {l r : List (Part k m)} (p : l.Perm r) : top l = top r := by
  have ar := (p.map size).sum_eq
  rw [top, top, ar]
  split
  next h =>
    have s := labels_shape (ar.trans h)
    have t := labels_shape h
    obtain ⟨e,he⟩ := ThreePlane.Exchange.Algorithm.Extension.positions p
    let C := AlgebraicClosure ℚ
    obtain ⟨u,_⟩ := ThreePlane.Exchange.flag_constants ℚ C s
    obtain ⟨v,_⟩ := ThreePlane.Exchange.flag_constants C ℚ t
    obtain ⟨f,_⟩ := ThreePlane.Exchange.Algorithm.Extension.relabel C s t e
      (fun i => congrArg get (he i))
    exact Nat.card_congr (u.trans (f.trans v))
  rfl

theorem top_single (x : Part k m) : top [x] = if size x = k*m then 1 else 0 := by
  have ar : ([x].map size).sum = size x := by simp
  rw [top, ar]
  split
  next h =>
    have s := labels_shape (ar.trans h)
    apply Opposite.small ℚ s
    · intro i j ne
      exact (ne (Subsingleton.elim (α := Fin 1) i j)).elim
    exact (Finset.card_le_univ _).trans (by simp)
  rfl

/-- The coefficient at `z` of the product indexed by `l`. -/
noncomputable def product (l : List (Part k m)) (z : Part k m) : ℕ :=
  top (dual z :: l)

noncomputable def binary (x y z : Part k m) := product [x,y] z

theorem product_nil (z : Part k m) : product [] z = if size z = 0 then 1 else 0 := by
  rw [product, top_single]
  have := size_dual_add z
  split <;> split <;> omega

theorem product_vanish {l : List (Part k m)} {z : Part k m}
    (h : (l.map size).sum ≠ size z) : product l z = 0 := by
  have := size_dual_add z
  rw [product,top,ite_eq_right]
  rw [List.map_cons,List.sum_cons]
  omega

theorem binary_comm (x y z : Part k m) : binary x y z = binary y x z :=
  top_perm (.cons _ (.swap _ _ _))

theorem split_pair (F : Factor k m) (l : List (Part k m)) (x y z : Part k m) :
    product (x :: y :: l) z = ∑ w : Part k m, binary x y w * product (w :: l) z := by
  have p : (dual z :: x :: y :: l).Perm ([x,y] ++ dual z :: l) :=
    (List.Perm.swap x (dual z) (y :: l)).trans (.cons _ (.swap _ _ _))
  rw [product, top_perm p, F]
  exact Finset.sum_congr rfl fun w _ =>
    congrArg (fun a => binary x y w * a) (top_perm (.swap _ _ _))

theorem split_one (F : Factor k m) (l : List (Part k m)) (y z : Part k m) :
    product (y :: l) z = ∑ w : Part k m, product l w * binary w y z := by
  have p : (dual z :: y :: l).Perm (l ++ [dual z,y]) :=
    List.perm_append_comm (l₁ := [dual z,y]) (l₂ := l)
  rw [product, top_perm p, F]
  exact Finset.sum_congr rfl fun w _ =>
    congrArg (fun a => product l w * a) (top_perm (.swap _ _ _))

theorem associative (F : Factor k m) (a b c d : Part k m) :
    (∑ w : Part k m, binary a b w * binary w c d) =
      ∑ w : Part k m, binary b c w * binary a w d := by
  change (∑ w : Part k m, binary a b w * product [w,c] d) = _
  rw [← split_pair F [c] a b d, split_one F [b,c] a d]
  exact Finset.sum_congr rfl fun w _ => congrArg (binary b c w * ·) (binary_comm w a d)

theorem top_sum (F : Factor k m) (l : List (Part k m)) :
    top l = ∑ z : Part k m, product l z * (if size z = k*m then 1 else 0) := by
  simpa only [List.append_nil, top_single, product] using F l []

/-- A horizontal strip of size `d` added to `x` results in `z`. -/
abbrev Strip (x : Part k m) (d : ℕ) (z : Part k m) : Prop :=
  size x + d = size z ∧ (∀ r, get x r ≤ get z r) ∧
    ∀ r u, r < u → get z u ≤ get x r

theorem horizontal_iff (x z : Part k m) :
    Horizontal m (get x) (get (dual z)) ↔
      (∀ r, get x r ≤ get z r) ∧ ∀ r u, r < u → get z u ≤ get x r := by
  simp only [Horizontal, get_dual, Fin.rev_rev]
  apply and_congr
  · exact forall_congr' fun r => by have := bound z r; omega
  exact forall_congr' fun _ => forall_congr' fun u => forall_congr' fun _ => by
    have := bound z u
    omega

theorem binary_row (x y z : Part k m) (row : ∀ i : Fin k, 0 < i.val → get y i = 0) :
    binary x y z = if Strip x (size y) z then 1 else 0 := by
  let l := [dual z,x,y]
  have ar : (l.map size).sum = k*m ↔ size x + size y = size z := by
    have := size_dual_add z
    simp only [l,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    omega
  change top l = _
  rw [top]
  split
  next h =>
    have s := labels_shape h
    let i : Fin 3 := 1
    let j : Fin 3 := 0
    let t : Fin 3 := 2
    have other (a : Fin l.length) (hi : a ≠ i) (hj : a ≠ j) (ht : a ≠ t) :
        ∀ r, labels l a r = 0 := by
      have c : ∀ u : Fin 3, u ≠ 1 → u ≠ 0 → u ≠ 2 → False := by decide
      exact (c a hi hj ht).elim
    have e := Opposite.triple ℚ s (i := i) (j := j) (t := t)
      (by decide) (by decide) (by decide) row other
    change genericDegree ℚ (k+m) m (labels l) =
      (if Horizontal m (get x) (get (dual z)) then 1 else 0) at e
    rw [e]
    simp only [horizontal_iff, Strip, ar.mp h, true_and]
  next h =>
    exact (ite_eq_right (fun v : Strip x (size y) z => h (ar.mpr v.1))).symm

end ThreePlane.Compute.LR.Product
