module

public import ThreeGlobal.ExchangeMinimum
public import ThreeGlobal.ExchangeFormula
public import Mathlib.LinearAlgebra.Trace

/-!
# Polynomial assertions about arbitrary packets on the inward star

We use a square idempotent at each vertex, of prescribed trace. A subspace
can have many such projectors. All comparisons below concern their
images and so are independent of that choice. In particular, to count
distinct subspaces it would be incorrect to test distinct projectors.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Projection

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute Module Matrix

/-- An executable list for a finite encodable type. No choice of coordinates
for subspaces is needed. -/
def enum (I : Type) [Encodable I] [Fintype I] : List I :=
  letI := LinearOrder.lift' (α := I) Encodable.encode Encodable.encode_injective
  Finset.univ.sort

@[simp] theorem mem_enum {I : Type} [Encodable I] [Fintype I] (i : I) : i ∈ enum I := by
  unfold enum
  simp only [Finset.mem_sort, Finset.mem_univ]

variable {L T σ ι : Type} [Field L] {n m : ℕ}

abbrev rangeOf (p : Matrix (Fin n) (Fin n) L) := LinearMap.range p.mulVecLin

private theorem in_range {p : Matrix (Fin n) (Fin n) L} (idp : p*p = p)
    (x : Fin n → L) : x ∈ rangeOf p ↔ p *ᵥ x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Matrix.mulVecLin_apply,mulVec_mulVec,idp]
  intro h
  exact ⟨x,h⟩

private theorem proj_exists (V : Submodule L (Fin n → L)) :
    ∃ p : Matrix (Fin n) (Fin n) L, p*p = p ∧ rangeOf p = V := by
  obtain ⟨g,hg⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.injective_subtype)
  let p := LinearMap.toMatrix' (V.subtype.comp g)
  have eq : p.mulVecLin = V.subtype.comp g := LinearMap.mulVecLin_toMatrix' _
  refine ⟨p,?_,?_⟩
  · apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,eq,LinearMap.comp_assoc,← LinearMap.comp_assoc g,hg,
      LinearMap.id_comp]
  rw [rangeOf,eq]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact (g x).property
  intro x hx
  refine ⟨x,?_⟩
  exact congrArg Subtype.val (congrArg (fun f : V →ₗ[L] V => f ⟨x,hx⟩) hg)

private theorem trace_eq {p : Matrix (Fin n) (Fin n) L} (idp : p*p = p) :
    p.trace = (finrank L (rangeOf p) : L) := by
  have split : p.mulVecLin.rangeRestrict.comp (rangeOf p).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext ((in_range idp x.val).mp x.property)
  rw [← Matrix.trace_mulVecLin_eq]
  exact (LinearMap.trace_comp_comm' p.mulVecLin.rangeRestrict (rangeOf p).subtype).trans
    (by rw [split,LinearMap.trace_id])

private theorem carries_iff {p : Matrix (Fin n) (Fin n) L} {q : Matrix (Fin m) (Fin m) L}
    (hq : q*q = q) (a : Matrix (Fin m) (Fin n) L) :
    q * (a*p) = a*p ↔ Carries a (rangeOf p) (rangeOf q) := by
  constructor
  · rintro eq _ ⟨x,rfl⟩
    rw [in_range hq,Matrix.mulVecLin_apply,mulVec_mulVec x a p,mulVec_mulVec,eq]
  intro h
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,← in_range hq,← mulVec_mulVec]
  exact h _ ⟨x,rfl⟩

private theorem le_iff {p q : Matrix (Fin n) (Fin n) L} (hq : q*q = q) :
    q*p = p ↔ rangeOf p ≤ rangeOf q := by
  constructor
  · rintro eq _ ⟨x,rfl⟩
    rw [in_range hq,Matrix.mulVecLin_apply,mulVec_mulVec,eq]
  intro h
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,← in_range hq]
  exact h ⟨x,rfl⟩

def total (f : Fin n → Term T σ) : Term T σ :=
  ((List.finRange n).map f).foldr (· + ·) 0

private theorem eval_total (x : T → L) (y : σ → L) (f : Fin n → Term T σ) :
    Term.eval x y (total f) = ∑ i, Term.eval x y (f i) := by
  rw [← List.toFinset_finRange n,List.sum_toFinset _ (List.nodup_finRange n),total]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

abbrev Mat (n m : ℕ) (A : Type) := Matrix (Fin n) (Fin m) A

def ev (x : T → L) (y : σ → L) (A : Mat n m (Term T σ)) : Mat n m L :=
  A.map (Term.eval x y)

def mul {k : ℕ} (A : Mat n k (Term T σ)) (B : Mat k m (Term T σ)) :
    Mat n m (Term T σ) := Matrix.of fun i j => total fun z => A i z * B z j

private theorem ev_mul {k : ℕ} (x : T → L) (y : σ → L)
    (A : Mat n k (Term T σ)) (B : Mat k m (Term T σ)) :
    ev x y (mul A B) = ev x y A * ev x y B := by
  ext i j
  simp only [ev,mul,map_apply,of_apply,eval_total,Term.eval_mul,Matrix.mul_apply]

def same (A B : Mat n m (Term T σ)) : QF T σ :=
  QF.all (List.finRange n) fun i =>
    QF.all (List.finRange m) fun j => .eq0 (A i j - B i j)

private theorem holds_same (x : T → L) (y : σ → L) (A B : Mat n m (Term T σ)) :
    QF.Holds x y (same A B) ↔ ev x y A = ev x y B := by
  simp [same,ev,← Matrix.ext_iff,sub_eq_zero]

def negate : QF T σ → QF T σ
  | .truth => .falsity
  | .falsity => .truth
  | .eq0 p => .ne0 p
  | .ne0 p => .eq0 p
  | .and p q => .or (negate p) (negate q)
  | .or p q => .and (negate p) (negate q)

private theorem holds_negate (x : T → L) (y : σ → L) (a : QF T σ) :
    QF.Holds x y (negate a) ↔ ¬ QF.Holds x y a := by
  classical
  induction a <;> simp_all [negate]
  tauto

variable {J : Type}

abbrev Unknowns (ι J : Type) (n : ℕ) := J × Square ι n
abbrev Form (ι J : Type) (n : ℕ) := QF (Entry ι n) (Unknowns ι J n)
abbrev Scalar (ι J : Type) (n : ℕ) := Term (Entry ι n) (Unknowns ι J n)

def pr (j : J) (v : ArmVertex ι n) : Mat (armDim v) (armDim v) (Scalar ι J n) :=
  Matrix.of fun a b => .var (j,⟨v,a,b⟩)

def arr (a : ArmArrow ι n) :
    Mat (armDim (armTarget a)) (armDim (armSource a)) (Scalar ι J n) :=
  Matrix.of fun i j => .par ⟨a,i,j⟩

def atVertex (r : J → VectorZ ι n) (j : J) (v : ArmVertex ι n) : Form ι J n :=
  (same (mul (pr j v) (pr j v)) (pr j v)).and
    (.eq0 (total (fun i => pr j v i i) - .lit (r j v)))

def atArrow (j : J) (a : ArmArrow ι n) : Form ι J n :=
  let M := mul (arr a) (pr j (armSource a))
  same (mul (pr j (armTarget a)) M) M

def mat (y : Unknowns ι J n → L) (j : J) (v : ArmVertex ι n) :
    Mat (armDim v) (armDim v) L := Matrix.of fun a b => y (j,⟨v,a,b⟩)

def spaces (y : Unknowns ι J n → L) (j : J) : Packet ι n L :=
  fun v => rangeOf (mat y j v)

def Projectors (y : Unknowns ι J n → L) : Prop :=
  ∀ j v, mat y j v * mat y j v = mat y j v

variable (ar : ι → Arrows n L) (y : Unknowns ι J n → L)

private theorem ev_pr (j : J) (v : ArmVertex ι n) :
    ev (entries ar) y (pr j v) = mat y j v := rfl

private theorem ev_arr (a : ArmArrow ι n) :
    ev (entries ar) y (arr a) = matrixOf ar a := rfl

private theorem holds_vertex [CharZero L] (r : J → VectorZ ι n) (j : J) (v : ArmVertex ι n) :
    QF.Holds (entries ar) y (atVertex r j v) ↔
      mat y j v * mat y j v = mat y j v ∧ rk (spaces y j) v = r j v := by
  rw [atVertex,QF.Holds,holds_same,ev_mul,ev_pr,QF.Holds,Term.eval_sub,
    eval_total,sub_eq_zero]
  apply and_congr_right
  intro h
  change (mat y j v).trace = ((r j v : ℤ) : L) ↔ _
  rw [trace_eq h,← Int.cast_natCast,Int.cast_inj]
  rfl

private theorem holds_arrow (hp : Projectors y) (j : J) (a : ArmArrow ι n) :
    QF.Holds (entries ar) y (atArrow j a) ↔
      matrixOf ar a ∈ stable (spaces y j (armSource a)) (spaces y j (armTarget a)) := by
  simp only [atArrow,holds_same,ev_mul,ev_arr,ev_pr]
  exact carries_iff (hp j (armTarget a)) _

private theorem projectors_for (V : J → Packet ι n L) :
    ∃ y : Unknowns ι J n → L, Projectors y ∧ spaces y = V := by
  choose p hp hV using fun j v => proj_exists (V j v)
  exact ⟨fun x => p x.1 x.2.1 x.2.2.1 x.2.2.2,hp,funext fun j => funext (hV j)⟩

variable [Fintype ι] [Encodable ι] [Fintype J] [Encodable J]

def within (i j : J) : Form ι J n :=
  QF.all (enum (ArmVertex ι n)) fun v => same (mul (pr j v) (pr i v)) (pr i v)

omit [Fintype J] [Encodable J] in
private theorem holds_within (hp : Projectors y) (i j : J) :
    QF.Holds (entries ar) y (within i j) ↔ spaces y i ≤ spaces y j := by
  simp only [within,QF.holds_all,mem_enum,true_implies,holds_same,ev_mul,ev_pr,
    le_iff (hp j _)]
  rfl

/-- A system over independent arrows with required inclusions and
non-inclusions. The latter are particularly useful for counting. -/
def pattern (r : J → VectorZ ι n) (sub exclude : J → J → Bool) : Form ι J n :=
  .and (QF.all (enum J) fun j =>
    QF.all (enum (ArmVertex ι n)) fun v => atVertex r j v)
    (.and (QF.all (enum J) fun j =>
      QF.all (enum (ArmArrow ι n)) fun a => atArrow j a)
      (QF.all (enum J) fun i => QF.all (enum J) fun j =>
        .and (if sub i j then within i j else .truth)
          (if exclude i j then negate (within i j) else .truth)))

private theorem holds_gate (x : T → L) (z : σ → L) (c : Bool) (p : QF T σ) :
    QF.Holds x z (if c then p else .truth) ↔ (c = true → QF.Holds x z p) := by
  cases c <;> simp

/-- The assertions test actual packets and arbitrary containments,
including when the complement ranks drop along an arm. -/
theorem pattern_iff [CharZero L] (r : J → VectorZ ι n) (sub exclude : J → J → Bool) :
    (∃ y, QF.Holds (entries ar) y (pattern r sub exclude)) ↔
      ∃ X : J → Packet ι n L, (∀ j, preserved ar (X j) ∧ rk (X j) = r j) ∧
        ∀ i j, (sub i j = true → X i ≤ X j) ∧ (exclude i j = true → ¬ X i ≤ X j) := by
  have aux (z : Unknowns ι J n → L) :
      QF.Holds (entries ar) z (pattern r sub exclude) ↔
        Projectors z ∧ (∀ j, preserved ar (spaces z j) ∧ rk (spaces z j) = r j) ∧
          ∀ i j, (sub i j = true → spaces z i ≤ spaces z j) ∧
            (exclude i j = true → ¬ spaces z i ≤ spaces z j) := by
    simp only [pattern,QF.Holds,QF.holds_all,mem_enum,true_implies,holds_vertex,holds_gate,
      holds_negate]
    constructor
    · rintro ⟨h,k,c⟩
      have hp : Projectors z := fun j v => (h j v).1
      refine ⟨hp,fun j => ⟨fun a => (holds_arrow ar z hp j a).mp (k j a),
        funext fun v => (h j v).2⟩,?_⟩
      simpa only [holds_within ar z hp] using c
    rintro ⟨hp,h,c⟩
    refine ⟨fun j v => ⟨hp j v,congrFun (h j).2 v⟩,
      fun j a => (holds_arrow ar z hp j a).mpr ((h j).1 a),?_⟩
    simpa only [holds_within ar z hp] using c
  constructor
  · rintro ⟨z,h⟩
    exact ⟨spaces z,(aux z |>.mp h).2⟩
  rintro ⟨X,h⟩
  obtain ⟨z,hp,rfl⟩ := projectors_for X
  exact ⟨z,(aux z).mpr ⟨hp,h⟩⟩

variable [CharZero L]

/-- At least `k` distinct packets. Non-inclusion expresses distinction
because the prescribed rank vectors agree at every vertex. -/
def many (r : VectorZ ι n) (k : ℕ) : Form ι (Fin k) n :=
  pattern (fun _ => r) (fun _ _ => false) (fun i j => decide (i ≠ j))

theorem many_iff (r : VectorZ ι n) (k : ℕ) [Finite (Fiber ar r)] :
    (∃ y, QF.Holds (entries ar) y (many r k)) ↔ k ≤ Nat.card (Fiber ar r) := by
  classical
  let := Fintype.ofFinite (Fiber ar r)
  rw [many,pattern_iff,Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨X,h,c⟩
    let f : Fin k → Fiber ar r := fun i => ⟨X i,h i⟩
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact (c i j).2 (decide_eq_true ne) (le_of_eq (congrArg Subtype.val eq))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
  intro h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (Fiber ar r) by rw [Fintype.card_fin]; exact h)
  refine ⟨fun j => (f j).val,fun j => (f j).property,fun i j => ⟨by simp,?_⟩⟩
  intro ne le
  exact of_decide_eq_true ne (f.injective (Subtype.ext
    (eq_of_rk_le le ((f j).property.2.trans (f i).property.2.symm).le)))

/-- Two nested packets. No constraint on the two quotient flags. -/
def nested (a r : VectorZ ι n) : Form ι Bool n :=
  pattern (fun i => if i then r else a) (fun i j => !i && j) (fun _ _ => false)

theorem nested_iff (a r : VectorZ ι n) :
    (∃ y, QF.Holds (entries ar) y (nested a r)) ↔
      ∃ A : Fiber ar a, ∃ X : Fiber ar r, A.val ≤ X.val := by
  rw [nested,pattern_iff]
  constructor
  · rintro ⟨V,h,c⟩
    exact ⟨⟨_,h false⟩,⟨_,h true⟩,(c false true).1 rfl⟩
  rintro ⟨A,X,le⟩
  refine ⟨fun i => if i then X.val else A.val,?_,?_⟩
  · intro i
    cases i
    · exact A.property
    exact X.property
  intro i j
  cases i <;> cases j <;> simp [le]

/-- Ask for a common subpacket with rank `a` in distinct solutions.
The test does not require the intersection to have *exactly* that rank. -/
def common (r a : VectorZ ι n) : Form ι (Option Bool) n :=
  pattern (fun i : Option Bool => if i = none then a else r)
    (fun i j => decide (i = none ∧ j ≠ none))
    (fun i j => decide (i = some false ∧ j = some true))

theorem common_iff (r a : VectorZ ι n) :
    (∃ y, QF.Holds (entries ar) y (common r a)) ↔
      ∃ X Y : Fiber ar r, X ≠ Y ∧ ∃ A : Fiber ar a, A.val ≤ X.val ⊓ Y.val := by
  rw [common,pattern_iff]
  constructor
  · rintro ⟨V,h,c⟩
    refine ⟨⟨_,h (some false)⟩,⟨_,h (some true)⟩,?_,⟨_,h none⟩,
      le_inf ((c none (some false)).1 rfl) ((c none (some true)).1 rfl)⟩
    intro e
    exact (c (some false) (some true)).2 rfl (le_of_eq (congrArg Subtype.val e))
  rintro ⟨X,Y,ne,A,l⟩
  have lx : A.val ≤ X.val := l.trans inf_le_left
  have ly : A.val ≤ Y.val := l.trans inf_le_right
  have nn : ¬ X.val ≤ Y.val := fun le => ne (Subtype.ext
    (eq_of_rk_le le (Y.property.2.trans X.property.2.symm).le))
  refine ⟨fun i => match i with
    | none => A.val
    | some false => X.val
    | some true => Y.val,?_,?_⟩
  · rintro (_|(_|_))
    · exact A.property
    · exact X.property
    exact Y.property
  rintro (_|(_|_)) (_|(_|_)) <;> simp [lx,ly,nn]

end ThreePlane.Exchange.Algorithm.Projection
