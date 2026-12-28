module

public import ThreeGlobal.ExchangePieriCubic

/-!
# The two moving pairs of coordinates

Each of the two dual solutions has its own two normal rows.
An ordinary row of the packing either prescribes both entries
or specifies at most two slope evaluations. The four distinguished
labels are handled by the cubic interpolation.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double.Four

open ThreePlane.Frame ThreePlane.Profile.Tile Matrix MvPolynomial

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m} (t : Four s)

def axis (b j : Bool) : Fin n :=
  ⟨(if b then 2 else 0) + (if j then 1 else 0),by have := t.big; split_ifs <;> omega⟩

theorem axis_lt (b j : Bool) : (t.axis b j).val < 4 := by
  cases b <;> cases j <;> simp [axis]

theorem axis_ne (b : Bool) : t.axis b false ≠ t.axis b true := by
  cases b <;> simp [axis]

theorem axis_other (b j k : Bool) : t.axis b j ≠ t.axis (!b) k := by
  cases b <;> cases j <;> cases k <;> simp [axis]

def anchor (b : Bool) (i : ι) : Fin n :=
  ⟨a i 1 + (if b then t.take i else 0),by
    have := t.left_add i
    have := weight_add s i
    have := s.bound i 0
    have := s.size
    split <;> omega⟩

theorem anchor_bounds (b : Bool) (i : ι) :
    a i 1 ≤ (t.anchor b i).val ∧ (t.anchor b i).val ≤ a i 1 + t.take i ∧
      (t.anchor b i).val ≤ a i 0 := by
  have := t.left_add i
  have := weight_add s i
  dsimp [anchor]
  split <;> omega

theorem anchor_other (b : Bool) {i : ι} (hi : i ∈ t.labels) :
    t.anchor (!b) i ≠ t.anchor b i := by
  cases b <;> simp [anchor,take,hi]

theorem anchor_not_normal (b : Bool) (i : ι) : ¬t.normal (i,t.anchor b i) := by
  have := t.anchor_bounds b i
  simp only [normal,rect,short]
  omega

theorem positions (b : Bool) {i : ι} {c : Fin n} (le : c.val ≤ a i 0)
    (ne : c ≠ t.anchor b i) :
    t.normal (i,c) ∨ (i ∈ t.labels ∧ c = t.anchor (!b) i) := by
  by_cases h : t.normal (i,c)
  · exact .inl h
  right
  simp only [normal,rect,short] at h
  by_cases hi : i ∈ t.labels
  · refine ⟨hi,Fin.ext ?_⟩
    have hne := mt (@Fin.ext n c (t.anchor b i)) ne
    cases b <;> simp [anchor,take,hi] at hne h ⊢ <;> omega
  have hne := mt (@Fin.ext n c (t.anchor b i)) ne
  simp [anchor,take,hi] at hne h
  omega

def value (K : Type) [Field K] (b : Bool) (x : ι × Fin n) : R K ι n :=
  input K x.1 (t.axis b false) x.2 +
    C (slope K b x.1) * input K x.1 (t.axis b true) x.2

theorem value_zero (K : Type) [Field K] (b : Bool) (x : ι × Fin n) :
    constantCoeff (t.value K b x) = 0 := by simp [value,input]

variable (K : Type) [Field K] (b : Bool)

/-- The ordinary rows only see one label twice, or at most two distinct
labels once. They never use the four distinguished coordinates. -/
theorem interpolate_lane [CharZero K] (r : Fin n) :
    ∃ u v : R K ι n, constantCoeff u = 0 ∧ constantCoeff v = 0 ∧
      (∀ x : ι × Fin n, rect (a := a) x → t.lane x = r →
        u = input K x.1 (t.axis b false) x.2 ∧ v = input K x.1 (t.axis b true) x.2) ∧
      (∀ x : ι × Fin n, t.short x → t.lane x = r →
        u + C (slope K b x.1) * v = t.value K b x) := by
  by_cases rect_hit : ∃ x, rect (a := a) x ∧ t.lane x = r
  · obtain ⟨x,hx,ex⟩ := rect_hit
    refine ⟨input K x.1 (t.axis b false) x.2,input K x.1 (t.axis b true) x.2,
      by simp [input],by simp [input],?_,?_⟩
    · intro y hy ey
      rw [← t.alone hx (.inl hy) (ex.trans ey.symm)]
      exact ⟨rfl,rfl⟩
    intro y hy ey
    have e := t.alone hx (.inr hy) (ex.trans ey.symm)
    subst y
    rfl
  have no (x : ι × Fin n) (h : rect (a := a) x) (e : t.lane x = r) : False :=
    rect_hit ⟨x,h,e⟩
  by_cases hit : ∃ x, t.short x ∧ t.lane x = r
  swap
  · exact ⟨0,0,map_zero _,map_zero _,fun x h e => (no x h e).elim,
      fun x h e => (hit ⟨x,h,e⟩).elim⟩
  obtain ⟨x,hx,ex⟩ := hit
  by_cases next : ∃ y, x ≠ y ∧ t.short y ∧ t.lane y = r
  swap
  · refine ⟨t.value K b x,0,t.value_zero ..,map_zero _,fun y h e => (no y h e).elim,?_⟩
    intro y hy ey
    have eq : x = y := by_contra fun ne => next ⟨y,ne,hy,ey⟩
    rw [eq,mul_zero,add_zero]
  obtain ⟨y,ne,hy,ey⟩ := next
  have diff := mt (t.differ hx hy (ex.trans ey.symm)) ne
  have nz : slope K b y.1 - slope K b x.1 ≠ 0 :=
    sub_ne_zero.mpr ((distinct K b).ne (Ne.symm diff))
  let v := C ((slope K b y.1 - slope K b x.1)⁻¹) * (t.value K b y - t.value K b x)
  have hv : constantCoeff v = 0 := by simp [v,t.value_zero]
  refine ⟨t.value K b x - C (slope K b x.1) * v,v,by simp [t.value_zero,hv],hv,
    fun z h e => (no z h e).elim,?_⟩
  intro z hz ez
  rcases (t.at_most_two hx hy hz (ex.trans ey.symm) (ex.trans ez.symm)).resolve_left ne with h|h
  · subst z
    exact sub_add_cancel ..
  subst z
  have eq : (C (slope K b y.1) - C (slope K b x.1)) * v = t.value K b y - t.value K b x := by
    unfold v
    rw [← map_sub,← mul_assoc,← map_mul,mul_inv_cancel₀ nz,map_one,one_mul]
  rw [sub_mul] at eq
  calc
    _ = t.value K b x + (C (slope K b y.1) * v - C (slope K b x.1) * v) := by abel
    _ = t.value K b y := by rw [eq,add_sub_cancel]

structure Rows where
  u : Fin n → R K ι n
  v : Fin n → R K ι n
  zero : ∀ r, constantCoeff (u r) = 0 ∧ constantCoeff (v r) = 0
  full : ∀ x, rect (a := a) x → u (t.lane x) = input K x.1 (t.axis b false) x.2 ∧
    v (t.lane x) = input K x.1 (t.axis b true) x.2
  part : ∀ x, t.short x → u (t.lane x) + C (slope K b x.1) * v (t.lane x) = t.value K b x
  mix : ∀ i ∈ t.labels,
    u (t.axis (!b) true) - C (slope K (!b) i) * u (t.axis (!b) false) +
    C (slope K b i) * (v (t.axis (!b) true) - C (slope K (!b) i) * v (t.axis (!b) false)) =
      t.value K b (i,t.anchor (!b) i)

theorem rows_exist [CharZero K] : Nonempty (t.Rows K b) := by
  choose u v hu hv full part using t.interpolate_lane K b
  obtain ⟨U,V,P,Q,hU,hV,hP,hQ,eq⟩ := t.cross b
    (fun i => t.value K b (i,t.anchor (!b) i)) (fun _ => t.value_zero ..)
  let ch (f : Fin n → R K ι n) (w z : R K ι n) (r : Fin n) :=
    if r = t.axis (!b) true then w else if r = t.axis (!b) false then z else f r
  have late (x : ι × Fin n) (h : t.normal x) (j : Bool) :
      t.lane x ≠ t.axis (!b) j := by
    have := t.axis_lt (!b) j
    have := t.lane_ge h
    omega
  refine ⟨ch u U V,ch v P Q,fun r => ?_,fun x h => ?_,fun x h => ?_,fun i hi => ?_⟩
  · unfold ch
    split_ifs <;> simp only [hU,hV,hP,hQ,hu,hv,and_self]
  · simpa only [ch,ite_eq_right (late x (.inl h) true),ite_eq_right (late x (.inl h) false)]
      using full (t.lane x) x h rfl
  · simpa only [ch,ite_eq_right (late x (.inr h) true),ite_eq_right (late x (.inr h) false)]
      using part (t.lane x) x h rfl
  simpa [ch,t.axis_ne (!b)] using eq i hi

end ThreePlane.Compute.Pieri.Double.Four
