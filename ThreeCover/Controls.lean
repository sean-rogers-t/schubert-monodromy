module

public import ThreePlane.SchubertFiber
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Controls for the local Schubert fiber theorem

The three existence theorems in `ThreePlane.Cover.Controls` have only a
ground field as input. In particular the two divisorial examples construct
their own transcendence parameters.

* `control` checks the first and second lifts of a closed point directly.
* `nonvacuous` constructs four complete frames in dimension four with
  entry transcendence degree 63, a critical plane and a dual-number fiber.
* `nonvacuous3` checks the rank-three theorem over an algebraically closed
  extension, with entry transcendence degree 124 out of 125. A prescribed
  line reduces this problem on Gr(3,5) to the preceding one on Gr(2,4).
  This deliberate reduction checks the three-plane hypotheses against
  an independently understood fiber. Irreducible problems without a
  line reduction require separate examples.

These tests concern local fibers. They do not compute monodromy groups.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover.Controls

open Module ThreePlane ThreePlane.Frame ThreePlane.LocalLength

variable {L : Type*} [Field L]

abbrev V (L : Type*) := Fin 4 → L
abbrev G (L : Type*) [Field L] := Fin 4 → Frame L (Fin 4)

def boxes (_ : Fin 4) : Fin 2 → ℕ := ![1,0]

theorem shape : Shape boxes 4 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i
    change Antitone (![1,0] : Fin 2 → ℕ)
    decide
  · intro i j
    fin_cases j <;> decide +revert
  · rw [Fin.sum_univ_four]
    simp [Fin.sum_univ_two, boxes]

def row (i : Fin 4) : Dual L (V L) := LinearMap.proj i

def cut (r s : Dual L (V L)) := r.ker ⊓ s.ker

def H (L : Type*) [Field L] : Submodule L (V L) := cut (row 2) (row 3)

/-- Four middle steps. At t = 0 the graph equations force a scalar
matrix whose scalar has square zero. At t = 1 the origin is transverse. -/
def U (t : L) : Fin 4 → Submodule L (V L) := ![
  cut (row 0) (row 2),
  cut (row 1) (row 3),
  cut (row 0 - row 1) (row 2 - row 3),
  cut (row 0 - row 3) (row 2 - t • row 3)]

lemma cut_dim (r s : Dual L (V L)) (hs : ∀ a b, ∃ v, r v = a ∧ s v = b) :
    finrank L (cut r s) = 2 := by
  have h : Function.Surjective (r.prod s) := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx,hy⟩ := hs a b
    exact ⟨x, Prod.ext hx hy⟩
  have hr := (r.prod s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, finrank_prod, finrank_self,
    LinearMap.ker_prod, finrank_pi, Fintype.card_fin] at hr
  exact Nat.add_left_cancel hr

lemma Hdim : finrank L (H L) = 2 :=
  cut_dim _ _ fun a b => ⟨![0,0,a,b],rfl,rfl⟩

lemma Udim (t : L) (i) : finrank L (U t i) = 2 := by
  fin_cases i
  · exact cut_dim _ _ fun a b => ⟨![a,0,b,0],rfl,rfl⟩
  · exact cut_dim _ _ fun a b => ⟨![0,a,0,b],rfl,rfl⟩
  · exact cut_dim _ _ fun a b => ⟨![a,0,b,0],sub_zero _,sub_zero _⟩
  · refine cut_dim _ _ fun a b => ⟨![a,0,b,0],sub_zero _,?_⟩
    change b - t * 0 = b
    simp

theorem realize_middle (P : Submodule L (V L)) (hp : finrank L P = 2) :
    ∃ g : Frame L (Fin 4), flag g 2 = P := by
  obtain ⟨Q, h⟩ := P.exists_isCompl
  have hq : finrank L Q = 2 := by
    have hr := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, hp,
      finrank_pi, Fintype.card_fin] at hr
    omega
  let b := finBasisOfFinrankEq L P hp
  let c := finBasisOfFinrankEq L Q hq
  let g : Frame L (Fin 4) :=
    ((b.prod c).map (P.prodEquivOfIsCompl Q h)).reindex finSumFinEquiv
  have hg (j : Fin 2) : g (Fin.castAdd 2 j) = (b j).val := by
    unfold g
    rw [← finSumFinEquiv_apply_left, Basis.reindex_apply, Equiv.symm_apply_apply,
      Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst,
      Basis.prod_apply_inl_snd]
    simp
  refine ⟨g, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    let k : Fin 2 := ⟨j.val,hj⟩
    change g (Fin.castAdd 2 k) ∈ P
    rw [hg]
    exact (b k).property
  · rw [flag_dim, hp]
    decide

theorem frames (t : L) : ∃ g : G L, ∀ i, steps g boxes 2 i 0 = U t i := by
  choose g hg using fun i => realize_middle (U t i) (Udim t i)
  exact ⟨g,hg⟩

theorem last (g : G L) (i) : steps g boxes 2 i 1 = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [steps_dim g boxes rfl, finrank_pi, Fintype.card_fin]
  rfl

def x : V L := ![1,0,0,0]
def y : V L := ![0,1,0,0]

lemma xH : x ∈ H L := ⟨rfl,rfl⟩
lemma yH : y ∈ H L := ⟨rfl,rfl⟩

lemma plane_coordinates {v : V L} (hv : v ∈ H L) : v = v 0 • x + v 1 • y := by
  change v 2 = 0 ∧ v 3 = 0 at hv
  ext i
  fin_cases i <;> simp [x, y, hv.1, hv.2]

lemma ranks (t : L) (i) : finrank L ↥(H L ⊓ U t i) = 1 := by
  have aw : ∃ w ∈ H L ⊓ U t i, w ≠ 0 := by
    have hn : (x : V L) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hm : (y : V L) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    fin_cases i
    · exact ⟨y,⟨yH,rfl,rfl⟩,hm⟩
    · exact ⟨x,⟨xH,rfl,rfl⟩,hn⟩
    · refine ⟨x+y,⟨(H L).add_mem xH yH,?_,?_⟩,?_⟩
      · change 1 + (0 : L) - (0+1) = 0
        simp
      · change 0 + (0 : L) - (0+0) = 0
        simp
      · intro he
        have h : 1 + (0 : L) = 0 := congrFun he 0
        simp at h
    · refine ⟨y,⟨yH,sub_self _,?_⟩,hm⟩
      change (0 : L) - t * 0 = 0
      simp
  have b : ¬H L ≤ U t i := by
    intro hb
    fin_cases i <;> have hx := (hb xH).1 <;> have hy := (hb yH).1
    · exact one_ne_zero hx
    · exact one_ne_zero hy
    · change (1 : L) - 0 = 0 at hx
      simp at hx
    · change (1 : L) - 0 = 0 at hx
      simp at hx
  obtain ⟨w,hw,hn⟩ := aw
  have ha := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  rw [finrank_span_singleton hn] at ha
  have hb := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr b)
  rw [Hdim] at hb
  omega

variable {t : L} {g : G L}

theorem exact_step (hg : ∀ i, steps g boxes 2 i 0 = U t i) (i j) :
    finrank L ↥(H L ⊓ steps g boxes 2 i j) = j.val + 1 := by
  fin_cases j
  · change finrank L ↥(H L ⊓ steps g boxes 2 i 0) = 1
    rw [hg]
    exact ranks _ _
  · change finrank L ↥(H L ⊓ steps g boxes 2 i 1) = 2
    rw [last, inf_top_eq]
    exact Hdim

theorem solved (hg : ∀ i, steps g boxes 2 i 0 = U t i) :
    Solution g boxes 2 (H L) := ⟨Hdim,fun i j => (exact_step hg i j).ge⟩

lemma vertical_constraints (hg : ∀ i, steps g boxes 2 i 0 = U t i)
    {T : End L (V L)} (ht : T ∈ vertical (joint (H L) (steps g boxes 2))) :
    T y 2 = 0 ∧ T x 3 = 0 ∧ T x 2 = T y 3 ∧ t * T y 3 = 0 := by
  have h (i) (v) (hv : v ∈ H L ⊓ U t i) : T v ∈ H L ⊔ U t i := by
    rw [← hg] at hv ⊢
    simpa using ht i 0 v hv
  have ha : T y 2 = 0 := by
    obtain ⟨u, hu, w, hw, he⟩ :=
      Submodule.mem_sup.mp (h 0 y ⟨yH,rfl,rfl⟩)
    rw [← he]
    exact (congrArg₂ (· + ·) (show u 2 = 0 from hu.1)
      (show w 2 = 0 from hw.2)).trans (zero_add _)
  have hb : T x 3 = 0 := by
    obtain ⟨u, hu, w, hw, he⟩ :=
      Submodule.mem_sup.mp (h 1 x ⟨xH,rfl,rfl⟩)
    rw [← he]
    exact (congrArg₂ (· + ·) (show u 3 = 0 from hu.2)
      (show w 3 = 0 from hw.2)).trans (zero_add _)
  refine ⟨ha,hb,?_,?_⟩
  · have hv : x + y ∈ H L ⊓ U t 2 := by
      refine ⟨(H L).add_mem xH yH,?_,?_⟩
      · change 1 + (0 : L) - (0+1) = 0
        simp
      · change 0 + (0 : L) - (0+0) = 0
        simp
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp (h 2 _ hv)
    change u 2 = 0 ∧ u 3 = 0 at hu
    have hw' : w 2 = w 3 := sub_eq_zero.mp hw.2
    have h2 := congrFun he 2
    have h3 := congrFun he 3
    simp [map_add,hu.1,hu.2,ha,hb] at h2 h3
    exact h2.symm.trans (hw'.trans h3)
  · have hv : y ∈ H L ⊓ U t 3 := by
      refine ⟨yH,sub_self _,?_⟩
      change (0 : L) - t * 0 = 0
      simp
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp (h 3 _ hv)
    change u 2 = 0 ∧ u 3 = 0 at hu
    have hw' : w 2 = t * w 3 := sub_eq_zero.mp hw.2
    rw [← he, Pi.add_apply, hu.2, zero_add, ← hw']
    rw [← he, Pi.add_apply, hu.1, zero_add] at ha
    exact ha

lemma constraints_all (hg : ∀ i, steps g boxes 2 i 0 = U t i)
    {T : End L (V L)} (ht : T ∈ vertical (joint (H L) (steps g boxes 2)))
    {v : V L} (hv : v ∈ H L) :
    T v 2 = v 0 * T y 3 ∧ T v 3 = v 1 * T y 3 := by
  obtain ⟨ha,hb,hc,_⟩ := vertical_constraints hg ht
  have eq : T v = v 0 • T x + v 1 • T y := by
    exact (congrArg T (plane_coordinates hv)).trans (by simp)
  simp [eq,ha,hb,hc]

lemma critical_ne (hg : ∀ i, steps g boxes 2 i 0 = U t i)
    {T : End L (V L)} (ht : CriticalAt (H L) (steps g boxes 2) T) : T y 3 ≠ 0 := by
  intro he
  apply ht.2
  apply action_eq_zero.mpr
  intro v hv
  obtain ⟨ha,hb⟩ := constraints_all hg ht.1 hv
  rw [he, mul_zero] at ha hb
  exact ⟨ha,hb⟩

lemma transverse (hg : ∀ i, steps g boxes 2 i 0 = U (1:L) i) :
    JointTransverse (H L) (steps g boxes 2) := by
  apply ((solved hg).transverse_iff_exact_noncritical shape).mpr
  refine ⟨exact_step hg,?_⟩
  rintro ⟨T,hT⟩
  exact critical_ne hg hT (by simpa using (vertical_constraints hg hT.1).2.2.2)

theorem positive (L : Type*) [Field L] : Positive L boxes 4 2 := by
  obtain ⟨g,hg⟩ := frames (1 : L)
  exact ⟨g,H L,solved hg,transverse hg⟩

def X (L : Type*) [Field L] : End L (V L) :=
  (row 0).smulRight ![0,0,1,0] + (row 1).smulRight ![0,0,0,1]

lemma X_apply (v : V L) : X L v = ![0,0,v 0,v 1] := by
  ext i
  fin_cases i <;> simp [X,row]

theorem critical (hg : ∀ i, steps g boxes 2 i 0 = U (0:L) i) :
    Critical (H L) (steps g boxes 2) := by
  refine ⟨X L, ?_, ?_⟩
  · intro i j v hv
    change (X L - 0) v ∈ _
    rw [sub_zero, X_apply]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [hg] at hv ⊢
      fin_cases i
      · exact Submodule.mem_sup_right ⟨rfl,hv.2.1⟩
      · exact Submodule.mem_sup_right ⟨rfl,hv.2.1⟩
      · exact Submodule.mem_sup_right ⟨sub_self _,hv.2.1⟩
      · have he : v 0 = 0 := (sub_eq_zero.mp (show v 0 - v 3 = 0 from hv.2.1)).trans hv.1.2
        refine Submodule.mem_sup.mpr ⟨![-v 1,0,0,0],⟨rfl,rfl⟩,
          ![v 1,0,0,v 1],⟨sub_self _,?_⟩,?_⟩
        · change (0 : L) - 0 * v 1 = 0
          simp
        · ext r
          fin_cases r <;> simp [he]
    · rw [last,sup_top_eq]
      exact Submodule.mem_top
  · intro h
    have h' : X L y 3 = 0 := (action_eq_zero.mp h y yH).2
    rw [X_apply] at h'
    exact one_ne_zero h'

lemma obstruct (hg : ∀ i, steps g boxes 2 i 0 = U (0:L) i)
    {T : End L (V L)} (ht : CriticalAt (H L) (steps g boxes 2) T)
    {Z : End L (V L)} (hz : ∀ i, SecondLift (H L) (U (0:L) i) T Z) : False := by
  have av : y ∈ H L ⊓ U (0:L) 3 := by
    refine ⟨yH,sub_self _,?_⟩
    change (0 : L) - 0 * 0 = 0
    simp
  obtain ⟨a,ha,ha0,ha2⟩ := hz 0 y ⟨yH,rfl,rfl⟩
  obtain ⟨b,hb,hb0,hb2⟩ := hz 3 y av
  have h0 : T y 0 + a 0 = 0 := ha0.1
  have h1 : T y 0 + b 0 - (T y 3 + b 3) = 0 := hb0.1
  rw [show b 3 = 0 from hb.2] at h1
  have h2 : Z y 2 + a 0 * T y 3 = 0 := by
    rw [← (constraints_all hg ht.1 ha).1]
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp ha2
    change (Z y + T a) 2 = 0
    rw [← he,Pi.add_apply,show u 2 = 0 from hu.1,show w 2 = 0 from hw.2,zero_add]
  have h3 : Z y 2 + b 0 * T y 3 = 0 := by
    rw [← (constraints_all hg ht.1 hb).1]
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hb2
    have hw' : w 2 - 0 * w 3 = 0 := hw.2
    change (Z y + T b) 2 = 0
    rw [← he,Pi.add_apply,show u 2 = 0 from hu.1,zero_add]
    simpa using hw'
  have hm := critical_ne hg ht
  apply mul_ne_zero hm hm
  linear_combination h3 - h2 + (T y 3) * (h0 - h1)

lemma companion (hg : ∀ i, steps g boxes 2 i 0 = U (0:L) i)
    {T Y : End L (V L)} (ht : CriticalAt (H L) (steps g boxes 2) T)
    (hy : Y ∈ vertical (joint (H L) (steps g boxes 2))) :
    ∃ c : L, action (H L) (Y - c • T) = 0 := by
  refine ⟨Y y 3 / T y 3, action_eq_zero.mpr ?_⟩
  intro v hv
  obtain ⟨ha,hb⟩ := constraints_all hg ht.1 hv
  obtain ⟨hc,hd⟩ := constraints_all hg hy hv
  change Y v 2 - (Y y 3 / T y 3) * T v 2 = 0 ∧ Y v 3 - (Y y 3 / T y 3) * T v 3 = 0
  rw [ha,hb,hc,hd,mul_left_comm (_ / _),mul_left_comm (_ / _),div_mul_cancel₀ _ (critical_ne hg ht)]
  simp

theorem ring_double (hg : ∀ i, steps g boxes 2 i 0 = U (0:L) i) :
    Nonempty ((solved hg).fiberRing ≃ₐ[L] DualNumber L) := by
  let h := solved hg
  let B := h.chart
  have he (i) : B.RankLE (U (0:L) i) (finrank L (H L) - 1) := by
    rw [← hg,show finrank L (H L) - 1 = 2 - 1 by rw [Hdim]]
    exact h.equations i 0
  have vert (f) (hf : First h.point f) (T) (ht : B.Realizes f T) :
      T ∈ vertical (joint (H L) (steps g boxes 2)) := by
    intro i j v hv
    change (T - 0) v ∈ _
    rw [sub_zero]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [hg] at hv ⊢
      exact (he i).first (ranks _ _) ht hf v hv
    · rw [last, sup_top_eq]
      exact Submodule.mem_top
  obtain ⟨f,hf,hn⟩ := h.critical_tangent (critical hg)
  obtain ⟨T,ht⟩ := B.realizes f
  have hc : CriticalAt (H L) (steps g boxes 2) T :=
    ⟨vert _ hf _ ht,fun hh => hn (ht.detect hf hh)⟩
  refine ⟨localizedDualNumber _ (augIdeal_fg h.point) hf hn ?_ ?_⟩
  · intro e hu
    obtain ⟨Y,hy⟩ := B.realizes e
    obtain ⟨c,he⟩ := companion hg hc (vert _ hu _ hy)
    refine ⟨c,sub_eq_zero.mp ((hy.sub (ht.smul c)).detect ?_ he)⟩
    intro a b
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hf a b, hu a b]
    ring
  · rintro ⟨e,he'⟩
    obtain ⟨Z,hz⟩ := B.realizes e
    exact obstruct hg hc (Z := Z) fun i => (he i).second (ranks _ _) ht hz hf he'

/-! ## The Jordan family and its solution planes -/

namespace Generic

def z : V L := ![0,0,1,0]
def w : V L := ![0,0,0,1]

/-- Two complementary planes, the identity graph and a graph of a single
Jordan block with repeated eigenvalue r. -/
def W (r : L) : Fin 4 → Submodule L (V L) := ![
  cut (row 0) (row 2),
  cut (row 1) (row 3),
  cut (row 0 - row 1) (row 2 - row 3),
  cut (row 0 - (r • row 1 + row 3)) (row 2 - r • row 3)]

lemma dimW (r : L) (i) : finrank L (W r i) = 2 := by
  fin_cases i
  · exact cut_dim _ _ fun a b => ⟨![a,0,b,0],rfl,rfl⟩
  · exact cut_dim _ _ fun a b => ⟨![0,a,0,b],rfl,rfl⟩
  · exact cut_dim _ _ fun a b => ⟨![a,0,b,0],sub_zero _,sub_zero _⟩
  · refine cut_dim _ _ fun a b => ⟨![a,0,b,0],?_,?_⟩
    · change a - (r * 0 + 0) = a
      simp
    · change b - r * 0 = b
      simp

variable {r : L}

/-- Global support, including the complement of the graph chart. -/
theorem unique {P : Submodule L (V L)} (hP : finrank L P = 2)
    (hr : ∀ i, 1 ≤ finrank L ↥(P ⊓ W r i)) : P = H L := by
  let A := P ⊓ W r 0
  let B := P ⊓ W r 1
  have h0 : A ⊓ B = ⊥ := by
    refine disjoint_iff.mp (Submodule.disjoint_def.mpr ?_)
    intro v h0 h1
    have ha : v 0 = 0 ∧ v 2 = 0 := h0.2
    have hb : v 1 = 0 ∧ v 3 = 0 := h1.2
    ext i
    fin_cases i
    · exact ha.1
    · exact hb.1
    · exact ha.2
    · exact hb.2
  have hs : A ⊔ B ≤ P := sup_le inf_le_left inf_le_left
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h0,finrank_bot] at hdim
  have ha0 : 1 ≤ finrank L A := hr 0
  have hb0 : 1 ≤ finrank L B := hr 1
  have hp' : A ⊔ B = P := Submodule.eq_of_le_of_finrank_le hs (by omega)
  rw [hp',hP] at hdim
  have hv (i) : ∃ v, v ∈ P ⊓ W r i ∧ v ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro he
    have h' := hr i
    rw [he,finrank_bot] at h'
    omega
  obtain ⟨v,hvP,hv0⟩ := hv 2
  obtain ⟨w,hwP,hw0⟩ := hv 3
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (hp'.symm ▸ hvP.1 : v ∈ A ⊔ B)
  have ha' : a 0 = 0 ∧ a 2 = 0 := ha.2
  have hb' : b 1 = 0 ∧ b 3 = 0 := hb.2
  have h1 : v 0 = v 1 := sub_eq_zero.mp hvP.2.1
  have h2 : v 2 = v 3 := sub_eq_zero.mp hvP.2.2
  rw [← he] at h1 h2
  simp only [Pi.add_apply,ha'.1,ha'.2,hb'.1,hb'.2,zero_add,add_zero] at h1 h2
  have na : a ≠ 0 := by
    intro h
    rw [h] at h1 h2
    apply hv0
    rw [← he,h,zero_add]
    ext i
    fin_cases i
    · exact h1
    · exact hb'.1
    · exact h2
    · exact hb'.2
  have nb : b ≠ 0 := by
    intro h
    rw [h] at h1 h2
    apply hv0
    rw [← he,h,add_zero]
    ext i
    fin_cases i
    · exact ha'.1
    · exact h1.symm
    · exact ha'.2
    · exact h2.symm
  have hA : A = L ∙ a := (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
    (by rw [finrank_span_singleton na]; omega)).symm
  have hB : B = L ∙ b := (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
    (by rw [finrank_span_singleton nb]; omega)).symm
  have sw : w ∈ L ∙ a ⊔ L ∙ b := by
    rw [← hA,← hB,hp']
    exact hwP.1
  obtain ⟨_,ha'',_,hb'',he'⟩ := Submodule.mem_sup.mp sw
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp ha''
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hb''
  have h3 : w 0 = r * w 1 + w 3 := sub_eq_zero.mp hwP.2.1
  have h4 : w 2 - r * w 3 = 0 := hwP.2.2
  rw [← he'] at h3 h4
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha'.1,ha'.2,hb'.1,hb'.2,mul_zero,
    zero_add,add_zero,h1,h2] at h3 h4
  have hh : a 3 = 0 := by
    by_contra hn
    have hsz : s = r * d := mul_right_cancel₀ hn (by linear_combination h4)
    have hrz : d = 0 := (mul_eq_zero.mp (show d * a 3 = 0 by
      linear_combination (a 1) * hsz - h3)).resolve_right hn
    rw [hrz,mul_zero] at hsz
    exact hw0 (by simp [← he',hsz,hrz])
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [Hdim,hP])
  rw [← hp',hA,hB]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨ha'.2,hh⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨h2.trans hh,hb'.2⟩)

end Generic

/-- At repeated eigenvalue zero the Jordan family specializes to the
closed control. This identifies the global support even off the chart. -/
theorem singleton (hg : ∀ i, steps g boxes 2 i 0 = U (0:L) i) :
    solutions g boxes 2 = {H L} := by
  have hW : Generic.W (0 : L) = U 0 := by
    simp [Generic.W,U]
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨solved hg, ?_⟩
  intro P hp
  apply Generic.unique (r := (0 : L)) hp.1
  intro i
  rw [hW,← hg]
  exact hp.2 i 0

/-- A closed fiber whose localized Schubert ring is computed by direct
first and second lift calculations without a transcendence bound. -/
theorem control (L : Type*) [Field L] :
    Shape boxes 4 2 ∧ Positive L boxes 4 2 ∧ ∃ g : G L, ∃ h : Solution g boxes 2 (H L),
      solutions g boxes 2 = {H L} ∧
      (∀ i j, finrank L ↥(H L ⊓ steps g boxes 2 i j) = j.val + 1) ∧
      Critical (H L) (steps g boxes 2) ∧ Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) := by
  obtain ⟨g,hg⟩ := frames (0 : L)
  exact ⟨shape,positive L,g,solved hg,singleton hg,exact_step hg,critical hg,ring_double hg⟩

namespace Generic

variable {r : L}

lemma witness (r : L) (i) : 1 ≤ finrank L ↥(H L ⊓ W r i) := by
  have aw : ∃ w ∈ H L ⊓ W r i, w ≠ 0 := by
    have hn : (x : V L) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hm : (y : V L) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    fin_cases i
    · exact ⟨y,⟨yH,rfl,rfl⟩,hm⟩
    · exact ⟨x,⟨xH,rfl,rfl⟩,hn⟩
    · refine ⟨x+y,⟨(H L).add_mem xH yH,?_,?_⟩,?_⟩
      · change 1 + (0 : L) - (0+1) = 0
        simp
      · change 0 + (0 : L) - (0+0) = 0
        simp
      · intro he
        have h : 1 + (0 : L) = 0 := congrFun he 0
        simp at h
    · refine ⟨![r,1,0,0],⟨⟨rfl,rfl⟩,?_,?_⟩,fun h => one_ne_zero (congrFun h 1)⟩
      · change r - (r * 1 + 0) = 0
        simp
      · change 0 - r * 0 = 0
        simp
  obtain ⟨a,ha,hna⟩ := aw
  exact (finrank_span_singleton hna).symm.le.trans
    (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr ha))

lemma tangent (r : L) (i) (v : V L) (hv : v ∈ H L ⊓ W r i) : X L v ∈ H L ⊔ W r i := by
  rw [X_apply]
  fin_cases i
  · exact Submodule.mem_sup_right ⟨rfl,hv.2.1⟩
  · exact Submodule.mem_sup_right ⟨rfl,hv.2.1⟩
  · exact Submodule.mem_sup_right ⟨sub_self _,hv.2.1⟩
  · have he : v 0 - (r * v 1 + v 3) = 0 := hv.2.1
    rw [show v 3 = 0 from hv.1.2,add_zero] at he
    refine Submodule.mem_sup.mpr ⟨![-v 1,0,0,0],⟨rfl,rfl⟩,
      ![v 1,0,v 0,v 1],⟨?_,he⟩,?_⟩
    · change v 1 - (r * 0 + v 1) = 0
      simp
    · ext j
      fin_cases j <;> simp

variable {A : V L ≃ₗ[L] V L} {g : G L}

theorem properties (hg : ∀ i, steps g boxes 2 i 0 = (W r i).map A.toLinearMap) :
    let P := (H L).map A.toLinearMap
    Solution g boxes 2 P ∧ solutions g boxes 2 = {P} ∧ Critical P (steps g boxes 2) := by
  intro P
  have h : Solution g boxes 2 P := by
    refine ⟨(A.finrank_map_eq _).trans Hdim,?_⟩
    intro i j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · unfold P
      rw [hg,← Submodule.map_inf _ A.injective,A.finrank_map_eq]
      exact witness _ _
    · rw [last, inf_top_eq]
      exact ((A.finrank_map_eq _).trans Hdim).ge
  refine ⟨h, Set.eq_singleton_iff_unique_mem.mpr ⟨h,?_⟩, A.conj (X L), ?_, ?_⟩
  · intro Q hQ
    apply Eq.symm
    apply (Submodule.map_symm_eq_iff A).mp
    refine unique (r := r) ((A.symm.finrank_map_eq _).trans hQ.1) ?_
    intro i
    have hi : 1 ≤ finrank L ↥(Q ⊓ steps g boxes 2 i 0) := hQ.2 i 0
    have hstep := (Submodule.map_symm_eq_iff (p := W r i) A).mpr (hg i).symm
    rw [← hstep, ← Submodule.map_inf _ A.symm.injective,A.symm.finrank_map_eq]
    exact hi
  · intro i j v hv
    change (A.conj (X L) - 0) v ∈ _
    rw [sub_zero]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · unfold P at *
      rw [hg] at hv ⊢
      rw [← Submodule.map_inf _ A.injective,Submodule.mem_map_equiv] at hv
      rw [← Submodule.map_sup,Submodule.mem_map_equiv]
      change A.symm (A (X L (A.symm v))) ∈ _
      rw [A.symm_apply_apply]
      exact tangent r i _ hv
    · rw [last,sup_top_eq]
      exact Submodule.mem_top
  · intro hc
    have hh := action_eq_zero.mp hc (A y) (Submodule.mem_map.mpr ⟨y,yH,rfl⟩)
    change A (X L (A.symm (A y))) ∈ (H L).map A.toLinearMap at hh
    rw [Submodule.mem_map_equiv,A.symm_apply_apply,A.symm_apply_apply] at hh
    have hm : X L y 3 = 0 := hh.2
    rw [X_apply] at hm
    exact one_ne_zero hm

/-! ## Frame coordinates and transcendence degree -/

variable {K : Type*} [Field K] [Algebra K L]
abbrev Der (K L : Type*) [Field K] [Field L] [Algebra K L] := Derivation K L L

/-- A relation among columns cannot use one column whose entries
can be varied freely while keeping every other column fixed. -/
lemma free_column {n : ℕ} {c : Fin n → Fin n → L} (j : Fin n)
    (h : ∀ v : Fin n → L, ∃ D : Der K L,
      ∀ i k, D (c i k) = if i = j then v k else 0)
    (u : Fin n → L) (hu : ∑ i, u i • c i = 0) : u j = 0 := by
  let B := (Pi.basisFun L (Fin n)).constr L c
  have hb (a : Fin n → L) : B a = ∑ i, a i • c i := by
    simp [B, Basis.constr_apply_fintype]
  by_contra hn
  have hs : Function.Surjective B := by
    intro v
    obtain ⟨D,hD⟩ := h v
    refine ⟨-(u j)⁻¹ • (D ∘ u),?_⟩
    ext k
    have he : ∑ i, u i * c i k = 0 := by
      simpa [Finset.sum_apply] using congrFun hu k
    have hdiff := congrArg D he
    simp only [map_sum,Derivation.leibniz,hD,smul_eq_mul,mul_ite,mul_zero,
      Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_zero] at hdiff
    rw [map_smul,hb]
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Function.comp_apply]
    simp_rw [mul_comm (D _) (c _ k)]
    rw [eq_neg_of_add_eq_zero_right hdiff,neg_mul_neg,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  have hzero : B u = B 0 := by rw [hb,hu,map_zero]
  exact hn (congrFun (LinearMap.injective_iff_surjective.mpr hs hzero) j)

/-- Parameters for an ambient basis (16), the eigenvalue (1),
first two columns inside each plane (16), and free final columns (32). -/
abbrev J := (Fin 4 × Fin 4) ⊕ Unit ⊕ (Fin 4 × Fin 2 × Fin 2) ⊕ (Fin 4 × Fin 2 × Fin 4)

def b (s : J → L) (i k : Fin 4) : L := s (.inl (i,k))
def root (s : J → L) : L := s (.inr (.inl ()))
def coeff (s : J → L) (i : Fin 4) (j k : Fin 2) : L := s (.inr (.inr (.inl (i,j,k))))
def tail (s : J → L) (i : Fin 4) (j : Fin 2) (k : Fin 4) : L := s (.inr (.inr (.inr (i,j,k))))

variable {s : J → L}

lemma free_matrix {σ : Type*} {s : σ → L} {n : ℕ} {c : Fin n → Fin n → L}
    (hs : Function.Surjective (parameterMap K s))
    (f : Fin n × Fin n → σ) (hf : Function.Injective f)
    (hc : ∀ i j, c i j = s (f (i,j))) : LinearIndependent L c := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  refine free_column (K := K) j ?_ a ha
  intro v
  let w : Fin n × Fin n → L := fun p => if p.1 = j then v p.2 else 0
  let y : σ → L := Function.extend f w 0
  obtain ⟨D,hD⟩ := hs y
  refine ⟨D, fun i k => ?_⟩
  rw [hc]
  exact (congrFun hD (f (i,k))).trans (hf.extend_apply _ _ _)

lemma ambient (hs : Function.Surjective (parameterMap K s)) :
    ∃ A : V L ≃ₗ[L] V L, ∀ i, A (Pi.basisFun L (Fin 4) i) = b s i := by
  have hi : LinearIndependent L (b s) :=
    free_matrix hs Sum.inl Sum.inl_injective (fun _ _ => rfl)
  let B := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  refine ⟨(Pi.basisFun L (Fin 4)).equiv B (Equiv.refl _), ?_⟩
  intro i
  rw [Basis.equiv_apply]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi _) _

def inside (r : L) (i : Fin 4) (d : Fin 2 → L) : V L :=
  ![ ![0,d 0,0,d 1], ![d 0,0,d 1,0], ![d 0,d 0,d 1,d 1],
     ![r * d 0 + d 1,d 0,r * d 1,d 1] ] i

def idx (i : Fin 4) (k : Fin 2) : Fin 4 :=
  if i = 1 then ![0,2] k else ![1,3] k

theorem read_inside (r : L) (i : Fin 4) (d : Fin 2 → L) (k : Fin 2) :
    inside r i d (idx i k) = d k := by
  fin_cases i <;> fin_cases k <;> simp [idx,inside]

theorem inside_W (r : L) (i : Fin 4) (d : Fin 2 → L) : inside r i d ∈ W r i := by
  fin_cases i
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨sub_self _,sub_self _⟩
  · exact ⟨sub_self _,sub_self _⟩

def early (s : J → L) (i : Fin 4) (j : Fin 2) : V L :=
  inside (root s) i (coeff s i j)

def cols (s : J → L) (i : Fin 4) : Fin 4 → V L :=
  ![early s i 0,early s i 1,tail s i 0,tail s i 1]

lemma early_free (hs : Function.Surjective (parameterMap K s)) (i : Fin 4) :
    LinearIndependent L (early s i) := by
  have hc : LinearIndependent L (coeff s i) :=
    free_matrix hs (fun p => .inr (.inr (.inl (i,p)))) (by intro p q he; simpa using he)
      (fun _ _ => rfl)
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp hc a
  ext k
  simpa only [Finset.sum_apply,Pi.smul_apply,early,read_inside,Pi.zero_apply] using
    congrFun ha (idx i k)

lemma late_free (hs : Function.Surjective (parameterMap K s)) (i : Fin 4)
    (j : Fin 2) (v : V L) :
    ∃ D : Der K L, ∀ u k,
      D (cols s i u k) = if u = Fin.natAdd 2 j then v k else 0 := by
  let y : J → L := Sum.elim 0 (Sum.elim 0 (Sum.elim 0
    (fun p => if p.2.1 = j then v p.2.2 else 0)))
  obtain ⟨D,hD⟩ := hs y
  have hr : D (root s) = 0 := congrFun hD _
  have hc (i a b) : D (coeff s i a b) = 0 := congrFun hD _
  have ht (a b) : D (tail s i a b) = if a = j then v b else 0 := congrFun hD _
  have he (a k) : D (early s i a k) = 0 := by
    unfold early inside
    fin_cases i <;> fin_cases k <;> simp [map_add,Derivation.leibniz,hr,hc]
  refine ⟨D,fun u k => ?_⟩
  fin_cases u <;> fin_cases j <;> simp [cols,he,ht]

lemma independent (hs : Function.Surjective (parameterMap K s)) (i : Fin 4) :
    LinearIndependent L (cols s i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have ha2 : a 2 = 0 := free_column (K := K) 2 (late_free hs i 0) a ha
  have ha3 : a 3 = 0 := free_column (K := K) 3 (late_free hs i 1) a ha
  have hf : ∑ j : Fin 2, (![a 0,a 1] j) • early s i j = 0 := by
    simpa [Fin.sum_univ_two,Fin.sum_univ_four,ha2,ha3,cols] using ha
  have h := Fintype.linearIndependent_iff.mp (early_free hs i) _ hf
  fin_cases j
  · exact h 0
  · exact h 1
  · exact ha2
  · exact ha3

lemma choose_frames (hs : Function.Surjective (parameterMap K s)) (A : V L ≃ₗ[L] V L) :
    ∃ g : G L, (∀ i j, g i j = A (cols s i j)) ∧
      (∀ i, steps g boxes 2 i 0 = (W (root s) i).map A.toLinearMap) := by
  let g : G L := fun i =>
    (basisOfLinearIndependentOfCardEqFinrank (independent hs i) (by simp)).map A
  have he (i j) : g i j = A (cols s i j) := by
    unfold g
    rw [Basis.map_apply,coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨g, he, fun i => ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [he]
    refine Submodule.mem_map.mpr ⟨_,?_,rfl⟩
    change j.val < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact inside_W (root s) i (coeff s i 0)
    · exact inside_W (root s) i (coeff s i 1)
  rw [A.finrank_map_eq,dimW,steps_dim g boxes rfl]
  exact le_rfl

def mm (D : Der K L) : V L →+ V L := (connection (Fin 4) D).vec

lemma mm_apply (D : Der K L) (v : V L) (k) : mm D v k = D (v k) := rfl

/-- Intersecting the infinitesimal stabilizers of the four middle steps
forces the common repeated eigenvalue to be constant. The remaining
centralizer is killed by two entries. -/
lemma centralizer [CharZero L] {r : L} {T : End L (V L)} (D : Der K L)
    (h : ∀ i v, v ∈ W r i → T v + mm D v ∈ W r i)
    (h0 : T x 0 = 0) (h2 : T z 0 = 0) : T = 0 ∧ D r = 0 := by
  have hx : mm D x = 0 := by ext i; fin_cases i <;> simp [mm_apply,x]
  have hy : mm D y = 0 := by ext i; fin_cases i <;> simp [mm_apply,y]
  have hz : mm D z = 0 := by ext i; fin_cases i <;> simp [mm_apply,z]
  have hw : mm D w = 0 := by ext i; fin_cases i <;> simp [mm_apply,w]
  have hp : T y + mm D y ∈ W r 0 := h 0 y ⟨rfl,rfl⟩
  have hq : T w + mm D w ∈ W r 0 := h 0 w ⟨rfl,rfl⟩
  have hu : T x + mm D x ∈ W r 1 := h 1 x ⟨rfl,rfl⟩
  have hv : T z + mm D z ∈ W r 1 := h 1 z ⟨rfl,rfl⟩
  rw [hy,add_zero] at hp
  rw [hw,add_zero] at hq
  rw [hx,add_zero] at hu
  rw [hz,add_zero] at hv
  change T y 0 = 0 ∧ T y 2 = 0 at hp
  change T w 0 = 0 ∧ T w 2 = 0 at hq
  change T x 1 = 0 ∧ T x 3 = 0 at hu
  change T z 1 = 0 ∧ T z 3 = 0 at hv
  have hdiag (v : V L) (ha : v 0 = v 1) (hb : v 2 = v 3) (hc : mm D v = 0) :
      T v 0 = T v 1 ∧ T v 2 = T v 3 := by
    have he := h 2 v ⟨sub_eq_zero.mpr ha,sub_eq_zero.mpr hb⟩
    rw [hc,add_zero] at he
    exact ⟨sub_eq_zero.mp he.1,sub_eq_zero.mp he.2⟩
  have ha := hdiag (x+y) (by simp [x,y]) (by simp [x,y]) (by simp [hx,hy])
  have hb := hdiag (z+w) (by simp [z,w]) (by simp [z,w]) (by simp [hz,hw])
  simp only [map_add,Pi.add_apply,h0,h2,hp.1,hp.2,hq.1,hq.2,hu.1,hu.2,hv.1,hv.2,
    add_zero,zero_add] at ha hb
  have hrj (v : V L) (h1 : v 0 = r * v 1 + v 3) (h3 : v 2 = r * v 3) :
      let a := T v + mm D v
      a 0 = r * a 1 + a 3 ∧ a 2 = r * a 3 := by
    have he := h 3 v ⟨sub_eq_zero.mpr h1,sub_eq_zero.mpr h3⟩
    exact ⟨sub_eq_zero.mp he.1,sub_eq_zero.mp he.2⟩
  have hm : mm D (r • x + y) = D r • x := by
    ext i
    fin_cases i <;> simp [mm_apply,x,y]
  have hn : mm D (x + r • z + w) = D r • z := by
    ext i
    fin_cases i <;> simp [mm_apply,x,z,w]
  have hc := (hrj (r • x+y) (by simp [x,y]) (by simp [x,y])).1
  have hd := hrj (x+r • z+w) (by simp [x,z,w]) (by simp [x,z,w])
  have hj : T y 1 = 0 := ha.1.symm
  have hk : T w 1 = 0 := hb.1.symm
  simp only [hm,hn,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h0,h2,hp.1,
    hq.1,hq.2,hu.1,hu.2,hv.1,hv.2,hj,hk,ha.2,hb.2,add_zero,zero_add,mul_zero] at hc hd
  simp [x,z] at hc hd
  have hr : D r = 0 := by
    apply (mul_eq_zero.mp (show 2 * D r = 0 from ?_)).resolve_left (by exact two_ne_zero)
    linear_combination hc + hd.2
  have hy3 : T y 3 = 0 := by linear_combination hr - hc
  have hw3 : T w 3 = 0 := by linear_combination -hd.1
  refine ⟨?_,hr⟩
  have tx : T x = 0 := by
    ext i
    fin_cases i
    · exact h0
    · exact hu.1
    · exact ha.2.trans hy3
    · exact hu.2
  have ty : T y = 0 := by
    ext i
    fin_cases i
    · exact hp.1
    · exact hj
    · exact hp.2
    · exact hy3
  have tz : T z = 0 := by
    ext i
    fin_cases i
    · exact h2
    · exact hv.1
    · exact hb.2.trans hw3
    · exact hv.2
  have tw : T w = 0 := by
    ext i
    fin_cases i
    · exact hq.1
    · exact hk
    · exact hq.2
    · exact hw3
  apply LinearMap.ext
  intro v
  have he : v = v 0 • x + v 1 • y + v 2 • z + v 3 • w := by
    ext i
    fin_cases i <;> simp [x,y,z,w]
  rw [he]
  simp [tx,ty,tz,tw]

variable {A : V L ≃ₗ[L] V L} {g : G L}

/-- Two extra entries of the ambient infinitesimal change of basis. -/
def extra (K : Type*) [Field K] [Algebra K L] (A : V L ≃ₗ[L] V L) :
    Der K L →ₗ[L] L × L :=
  let r := (row 0).comp A.symm.toLinearMap
  (r.comp (parameterMap K (A x))).prod (r.comp (parameterMap K (A z)))

theorem stationary [CharZero L] (ha : ∀ i, A (Pi.basisFun L (Fin 4) i) = b s i)
    (hg : ∀ i j, g i j = A (cols s i j))
    (hp : ∀ i, steps g boxes 2 i 0 = (W (root s) i).map A.toLinearMap)
    (D : Der K L) (hD : parameterMap K (flagEntries g) D = 0) (hex : extra K A D = 0) :
    parameterMap K s D = 0 := by
  have hg0 (i j) : mm D (g i j) = 0 := by
    ext k
    exact congrFun hD (i,j,k)
  have hstep (i) : ∀ v ∈ steps g boxes 2 i 0, mm D v ∈ steps g boxes 2 i 0 := by
    have hm : (connection (Fin 4) D).Moves (steps g boxes 2 i 0) 0 := by
      apply Connection.moves_span
      rintro _ ⟨j,hj,rfl⟩
      change mm D (g i j) - (0 : End L (V L)) (g i j) ∈ _
      simp [hg0]
    exact (connection _ D).moves_zero _ _ hm (by intros; simp)
  let T : End L (V L) :=
    A.symm.toLinearMap.comp ((connection (Fin 4) D).endDerivative A.toLinearMap)
  have hT (v) : T v + mm D v = A.symm (mm D (A v)) := by
    change A.symm (mm D (A v) - A (mm D v)) + mm D v = _
    rw [map_sub,A.symm_apply_apply,sub_add_cancel]
  have h (i) (v) (hv : v ∈ W (root s) i) : T v + mm D v ∈ W (root s) i := by
    rw [hT,← Submodule.mem_map_equiv,← hp]
    exact hstep i _ (by rw [hp];exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
  have hx : mm D x = 0 := by ext i; fin_cases i <;> simp [mm_apply,x]
  have hz : mm D z = 0 := by ext i; fin_cases i <;> simp [mm_apply,z]
  have h0 : T x 0 = 0 := by
    have hv := hT x
    rw [hx,add_zero] at hv
    rw [hv]
    exact congrArg Prod.fst hex
  have h2 : T z 0 = 0 := by
    have hv := hT z
    rw [hz,add_zero] at hv
    rw [hv]
    exact congrArg Prod.snd hex
  obtain ⟨ht,hr⟩ := centralizer D h h0 h2
  have hf (v) : mm D v = A.symm (mm D (A v)) := by
    simpa [ht] using hT v
  have hc (i j) : mm D (cols s i j) = 0 := by
    rw [hf,← hg,hg0,map_zero]
  have hb (i) : mm D (b s i) = 0 := by
    rw [← ha,← A.symm.map_eq_zero_iff,← hf]
    ext k
    rw [mm_apply,Pi.basisFun_apply,Pi.single_apply]
    split <;> simp
  apply funext
  rintro (⟨i,j⟩ | (u | (⟨i,j,k⟩ | ⟨i,j,k⟩)))
  · exact congrFun (hb i) j
  · cases u
    exact hr
  · have he : D (inside (root s) i (coeff s i j) (idx i k)) = 0 := by
      fin_cases j
      · exact congrFun (hc i 0) (idx i k)
      · exact congrFun (hc i 1) (idx i k)
    rw [read_inside] at he
    exact he
  · fin_cases j
    · exact congrFun (hc i 2) k
    · exact congrFun (hc i 3) k

/-- If the frozen frame entries together with two extra velocities force
all parameters to be constant, the frame rank loses at most two. -/
lemma rank_bound {σ τ : Type*} [Fintype σ] [Finite τ] {u : σ → L}
    (hs : Function.Surjective (parameterMap K u)) (y : τ → L)
    (e : Der K L →ₗ[L] L × L)
    (h : ∀ D, parameterMap K y D = 0 → e D = 0 → parameterMap K u D = 0) :
    Fintype.card σ ≤ finrank L (parameterMap K y).range + 2 := by
  let f := (parameterMap K y).rangeRestrict.prod e
  obtain ⟨q,hq⟩ := (parameterMap K u).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have hinj : Function.Injective (f.comp q) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p he
    have hb : parameterMap K y (q p) = 0 := congrArg Subtype.val (congrArg Prod.fst he)
    exact (LinearMap.congr_fun hq p).symm.trans (h _ hb (congrArg Prod.snd he))
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,finrank_prod,finrank_prod,finrank_self] at hr
  exact hr

/-- The 65 parameter velocities inject into the frame velocities
plus two centralizer entries. Thus the frame rank is at least 63. -/
theorem divisor [CharZero K] (hs : Function.Surjective (parameterMap K s))
    (ha : ∀ i, A (Pi.basisFun L (Fin 4) i) = b s i)
    (hg : ∀ i j, g i j = A (cols s i j))
    (hp : ∀ i, steps g boxes 2 i 0 = (W (root s) i).map A.toLinearMap) :
    Divisorial K g := by
  let _ : CharZero L := Algebra.charZero_of_charZero K L
  have hr := rank_bound hs (flagEntries g) (extra K A) (stationary ha hg hp)
  have hcard : Fintype.card J = 65 := by simp [J]
  rw [hcard] at hr
  unfold Divisorial
  rw [← parameterMap_finrank K]
  have hdim : finrank L (Fin 4 → End L (V L)) = 64 := by
    rw [finrank_pi_fintype]
    simp [End, V, finrank_linearMap]
  rw [hdim]
  exact Nat.le_of_succ_le_succ hr

variable (K) in
theorem full_example [CharZero K] (hs : AlgebraicIndependent K s) :
    ∃ (g : G L) (P : Submodule L (V L)) (h : Solution g boxes 2 P),
      Shape boxes 4 2 ∧ Positive L boxes 4 2 ∧ Divisorial K g ∧
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g)))).toNat = 63 ∧
      solutions g boxes 2 = {P} ∧ Critical P (steps g boxes 2) ∧
      (∃ ω B, Normal P (steps g boxes 2) ω ∧ Represents ω B ∧ shared B = P) ∧
      Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) := by
  have hd := parameterMap_surjective hs
  obtain ⟨A, ha⟩ := ambient hd
  obtain ⟨g,hg,hp⟩ := choose_frames hd A
  obtain ⟨h,hf,hc⟩ := properties hp
  have d := divisor hd ha hg hp
  have fin : (solutions g boxes 2).Finite := by rw [hf]; exact Set.finite_singleton _
  refine ⟨g,_,h,shape,positive L,d,?_,hf,hc,?_,?_⟩
  · have he := critical_defect shape d h hc
    rw [Fintype.card_fin] at he
    omega
  · obtain ⟨ω,B,rep,hdim,hall⟩ := generic_shared shape (positive L) d h hc
    obtain ⟨hn,hle⟩ := hall _ h hc
    exact ⟨ω,B,hn,rep,Submodule.eq_of_le_of_finrank_le hle (h.1.le.trans hdim)⟩
  exact h.double shape (positive L) d fin (by decide) hc

abbrev FunctionField (K : Type*) [Field K] := FractionRing (MvPolynomial J K)

end Generic

open Generic in
/-- The four single boxes on Gr(2,4) have a critical divisorial fiber.
The shared image equals the unique solution plane. -/
theorem nonvacuous (K : Type*) [Field K] [CharZero K] :
    let L := FunctionField K
    ∃ (g : G L) (P : Submodule L (V L)) (h : Solution g boxes 2 P),
      Shape boxes 4 2 ∧ Positive L boxes 4 2 ∧ Divisorial K g ∧
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g)))).toNat = 63 ∧
      solutions g boxes 2 = {P} ∧ Critical P (steps g boxes 2) ∧
      (∃ ω B, Normal P (steps g boxes 2) ω ∧ Represents ω B ∧ shared B = P) ∧
      Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) := by
  intro L
  let f := IsScalarTower.toAlgHom K (MvPolynomial J K) L
  have hf : Function.Injective f := IsFractionRing.injective _ _
  exact full_example K ((MvPolynomial.algebraicIndependent_X J K).map (f := f) hf.injOn)

/-! ## A line condition on Gr(3,5) -/

namespace Three
open Generic

abbrev U5 (L : Type*) := Fin 5 → L
abbrev I := Option (Fin 4)
abbrev G5 (L : Type*) [Field L] := I → Frame L (Fin 5)

def a : I → Fin 3 → ℕ := fun i => ![i.elim 2 (fun _ => 1),0,0]
theorem shape3 : Shape a 5 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i
    cases i
    · change Antitone (![2,0,0] : Fin 3 → ℕ)
      decide
    · change Antitone (![1,0,0] : Fin 3 → ℕ)
      decide
  · intro i j
    cases i <;> fin_cases j <;> decide +revert
  · rw [Fintype.sum_option,Fin.sum_univ_four]
    simp [Fin.sum_univ_three,a]

abbrev B5 (L : Type*) [Field L] := U5 L ≃ₗ[L] U5 L
def forget : U5 L →ₗ[L] V L := LinearMap.funLeft L L Fin.succ
def insert : V L →ₗ[L] U5 L where
  toFun v := Fin.cons 0 v
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp

def proj (A : B5 L) := forget.comp A.symm.toLinearMap
def lift (A : B5 L) := A.toLinearMap.comp insert

lemma proj_lift (A : B5 L) (v) : proj A (lift A v) = v := by
  change forget (A.symm (A (insert v))) = _
  rw [A.symm_apply_apply]
  ext k
  rfl

lemma drop (A : B5 L) (u : L) (v : V L) : proj A (A (Fin.cons u v)) = v := by
  change forget (A.symm (A (Fin.cons u v))) = _
  rw [A.symm_apply_apply]
  ext k
  rfl

lemma dim_preimage (A : B5 L) (P : Submodule L (V L)) :
    finrank L (P.comap (proj A)) = finrank L P + 1 := by
  let f : P.comap (proj A) →ₗ[L] P × L :=
    ((proj A).domRestrict (P.comap (proj A)) |>.codRestrict P (fun x => x.property)).prod
      (((LinearMap.proj 0 : Dual L (U5 L)).comp A.symm.toLinearMap).domRestrict _)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply A.symm.injective
    ext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.snd h
    | succ j => exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) j
  have hs : Function.Surjective f := by
    rintro ⟨v,u⟩
    have hv : A (Fin.cons u v.val) ∈ P.comap (proj A) := by
      rw [Submodule.mem_comap,drop]
      exact v.property
    refine ⟨⟨_,hv⟩, Prod.ext (Subtype.ext (drop _ _ _)) ?_⟩
    change A.symm (A (Fin.cons u v.val)) 0 = _
    rw [A.symm_apply_apply]
    rfl
  rw [(LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq,finrank_prod,finrank_self]

variable {g : Controls.G L} {G : G5 L} {A : B5 L} {P : Submodule L (V L)}
def Fits (A : B5 L) (g : Controls.G L) (G : G5 L) : Prop :=
  proj A (G none 0) = 0 ∧
  ∀ i j, proj A (G (some i) (Fin.castSucc j)) = g i j

lemma fits_line (hf : Fits A g G) (P : Submodule L (V L)) :
    steps G a 2 none 0 ≤ P.comap (proj A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change j.val < 1 at hj
  rw [show j = 0 by omega]
  exact (Submodule.mem_comap.mpr (hf.1.symm ▸ P.zero_mem))

lemma fits_map (hf : Fits A g G) (i : Fin 4) (n : ℕ) (hn : n ≤ 4) :
    (flag (G (some i)) n).map (proj A) = flag (g i) n := by
  unfold flag step
  rw [Submodule.map_span,Set.image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    let j' : Fin 4 := ⟨j.val,lt_of_lt_of_le hj hn⟩
    exact ⟨j',hj,(hf.2 i j').symm⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.castSucc,hj,hf.2 i j⟩

lemma fits_step (hf : Fits A g G) (i) :
    (steps G a 2 (some i) 0).map (proj A) = steps g boxes 2 i 0 :=
  fits_map hf i 2 (by decide)

lemma last3 (G : G5 L) (i) : steps G a 2 i 2 = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [steps_dim G a rfl,finrank_pi,Fintype.card_fin]
  rfl

lemma middle (G : G5 L) (i) : finrank L (steps G a 2 i 1) = 4 := by
  rw [steps_dim G a rfl]
  rfl

lemma fits_solution (hf : Fits A g G) (h : Solution g boxes 2 P) :
    Solution G a 2 (P.comap (proj A)) := by
  have hh : finrank L (P.comap (proj A)) = 3 := (dim_preimage A P).trans (by rw [h.1])
  refine ⟨hh,fun i j => ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · cases i with
    | none =>
      rw [inf_eq_right.mpr (fits_line hf P),steps_dim G a rfl]
      exact le_rfl
    | some i =>
      have he := h.2 i 0
      rw [← fits_step hf i,inf_comm,Submodule.map_inf_eq_map_inf_comap] at he
      rw [inf_comm]
      exact he.trans (Submodule.finrank_map_le _ _)
  · have hr := Submodule.finrank_sup_add_finrank_inf_eq (P.comap (proj A)) (steps G a 2 i 1)
    have hm := (P.comap (proj A) ⊔ steps G a 2 i 1 : Submodule L (U5 L)).finrank_le
    rw [finrank_pi,Fintype.card_fin] at hm
    rw [hh,middle] at hr
    exact show 2 ≤ finrank L ↥(P.comap (proj A) ⊓ steps G a 2 i 1) by omega
  · rw [last3,inf_top_eq,hh]
    exact le_rfl

lemma project_sum {S : Submodule L (U5 L)} {v : U5 L}
    (hv : proj A v ∈ P ⊔ S.map (proj A)) :
    v ∈ P.comap (proj A) ⊔ S := by
  obtain ⟨u,hu,_,⟨w,hw,rfl⟩,he⟩ := Submodule.mem_sup.mp hv
  refine Submodule.mem_sup.mpr ⟨v-w,?_,w,hw,sub_add_cancel _ _⟩
  rw [Submodule.mem_comap,map_sub,← he,add_sub_cancel_right]
  exact hu

lemma fits_critical {K : Type*} [Field K] [Algebra K L] [CharZero K]
    (hf : Fits A g G) (h : Solution g boxes 2 P)
    (hc : Critical P (steps g boxes 2)) (d : Divisorial K G) :
    Critical (P.comap (proj A)) (steps G a 2) := by
  obtain ⟨T,ht⟩ := hc
  refine ⟨(lift A).comp (T.comp (proj A)), ?_, ?_⟩
  · intro i j v hv
    change ((lift A).comp (T.comp (proj A)) - 0) v ∈ _
    rw [sub_zero,LinearMap.comp_apply,LinearMap.comp_apply]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · cases i with
      | none =>
        have hw : proj A v = 0 := by simpa only [Submodule.mem_comap,Submodule.mem_bot] using fits_line hf ⊥ hv.2
        simp [hw]
      | some i =>
        apply project_sum
        rw [proj_lift,fits_step hf]
        apply ht.vertical i 0
        exact ⟨hv.1,by rw [← fits_step hf]; exact Submodule.mem_map.mpr ⟨v,hv.2,rfl⟩⟩
    · have hh := fits_solution hf h
      have hr := Submodule.finrank_sup_add_finrank_inf_eq (P.comap (proj A)) (steps G a 2 i 1)
      rw [hh.1,middle,exact_ranks shape3 d hh] at hr
      have ht' : P.comap (proj A) ⊔ steps G a 2 i 1 = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_pi,Fintype.card_fin]
        exact Nat.add_right_cancel hr
      rw [ht']
      exact Submodule.mem_top
    · rw [last3,sup_top_eq]
      exact Submodule.mem_top
  · intro hz
    apply ht.2
    apply action_eq_zero.mpr
    intro v hv
    have hq : lift A v ∈ P.comap (proj A) := by rw [Submodule.mem_comap,proj_lift];exact hv
    have hr := action_eq_zero.mp hz _ hq
    change proj A (lift A (T (proj A (lift A v)))) ∈ P at hr
    rwa [proj_lift,proj_lift] at hr

lemma fits_transverse (hf : Fits A g G)
    (ht : JointTransverse P (steps g boxes 2))
    (he : ∀ i v, v ∈ steps G a 2 (some i) 0 → lift A (proj A v) = v)
    (hm : ∀ i, P.comap (proj A) ⊔ steps G a 2 i 1 = ⊤) :
    JointTransverse (P.comap (proj A)) (steps G a 2) := by
  intro Y
  let Y' := fun i => (proj A).comp ((Y (some i) - Y none).comp (lift A))
  obtain ⟨T,hT⟩ := ht Y'
  refine ⟨Y none + (lift A).comp (T.comp (proj A)),?_⟩
  intro i j v hv
  change (Y none + (lift A).comp (T.comp (proj A)) - Y i) v ∈ _
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · cases i with
    | none =>
      have hw : proj A v = 0 := by simpa only [Submodule.mem_comap,Submodule.mem_bot] using fits_line hf ⊥ hv.2
      simp [hw]
    | some i =>
      apply project_sum
      rw [fits_step hf]
      have hv' : proj A v ∈ P ⊓ steps g boxes 2 i 0 :=
        ⟨hv.1,by rw [← fits_step hf];exact Submodule.mem_map.mpr ⟨v,hv.2,rfl⟩⟩
      have hr : (T - Y' i) (proj A v) ∈ P ⊔ steps g boxes 2 i 0 := hT i 0 _ hv'
      simp only [Y',LinearMap.sub_apply,LinearMap.comp_apply,he i v hv.2,map_sub] at hr
      simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
        map_add,map_sub,proj_lift]
      convert hr using 1
      abel
  · rw [hm]
    exact Submodule.mem_top
  · rw [last3,sup_top_eq]
    exact Submodule.mem_top

/-- Independence of all five columns follows from the projected four
together with vanishing of the final coefficient in every relation. -/
lemma independent5 (A : B5 L) (g : Frame L (Fin 4)) (u : Fin 5 → U5 L)
    (hp : ∀ j, proj A (u (Fin.castSucc j)) = g j)
    (hz : ∀ y : U5 L, ∑ j, y j • u j = 0 → y 4 = 0) : LinearIndependent L u := by
  apply Fintype.linearIndependent_iff.mpr
  intro y hy j
  have hlast := hz y hy
  have he : ∑ i : Fin 4, y i.castSucc • g i = 0 := by
    rw [Fin.sum_univ_castSucc,show Fin.last 4 = (4 : Fin 5) by decide,hlast,zero_smul,add_zero] at hy
    simpa only [map_sum,map_smul,hp,map_zero] using congrArg (proj A) hy
  have hh := Fintype.linearIndependent_iff.mp g.linearIndependent (fun i => y i.castSucc) he
  by_cases h : j = 4
  · rw [h,hlast]
  exact hh ⟨j.val,by omega⟩

def pack (f : Fin 4 → U5 L) (u : U5 L) : Fin 5 → U5 L :=
  ![f 0,f 1,f 2,f 3,u]
omit [Field L] in
lemma pack_apply (f : Fin 4 → U5 L) (u) (i : Fin 4) : pack f u i.castSucc = f i := by
  fin_cases i <;> rfl

def e0 (L : Type*) [Field L] : U5 L := Fin.cons 1 0
def std (L : Type*) [Field L] := LinearEquiv.refl L (U5 L)

lemma positive3 (L : Type*) [Field L] : Positive L a 5 2 := by
  obtain ⟨g,hg⟩ := frames (1 : L)
  have hs := solved hg
  have ht := transverse hg
  let u := fun i => pack (fun j => insert (g i j)) (e0 L)
  have hproj (i j) : proj (std L) (u i (Fin.castSucc j)) = g i j := by
    unfold u
    rw [pack_apply]
    exact proj_lift (std L) _
  have hu (i) : LinearIndependent L (u i) := by
    apply independent5 (std L) (g i) (u i) (hproj i)
    intro y hy
    have hm := congrFun hy 0
    simpa [Fin.sum_univ_five,u,pack,insert,e0] using hm
  let gl := (Pi.basisFun L (Fin 5)).reindex (Equiv.swap 1 4)
  have h0 : gl 0 = e0 L := by
    rw [show gl = _ from rfl,Basis.reindex_apply,show (Equiv.swap (1 : Fin 5) 4).symm 0 = 0 by decide,
      Pi.basisFun_apply]
    ext j
    cases j using Fin.cases <;> simp [e0]
  have h4 : gl 4 = insert x := by
    rw [show gl = _ from rfl,Basis.reindex_apply,show (Equiv.swap (1 : Fin 5) 4).symm 4 = 1 by decide,
      Pi.basisFun_apply]
    ext j
    cases j using Fin.cases with
    | zero => simp [insert]
    | succ j => fin_cases j <;> simp [insert,x]
  let G : G5 L := Option.elim' gl (fun i => basisOfLinearIndependentOfCardEqFinrank (hu i) (by simp))
  have he (i j) : G (some i) j = u i j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (hu i) (by simp)) j
  have hf : Fits (std L) g G := by
    constructor
    · change proj (std L) (gl 0) = 0
      rw [h0]
      exact drop (std L) 1 0
    intro i j
    rw [he,hproj]
  refine ⟨G,_,fits_solution hf hs,fits_transverse hf ht ?_ ?_⟩
  · intro i v hv
    have hs' : steps G a 2 (some i) 0 ≤
        ((lift (std L)).comp (proj (std L)) - LinearMap.id).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change j.val < 2 at hj
      let k : Fin 4 := ⟨j.val,by omega⟩
      change lift (std L) (proj (std L) (G (some i) j)) - G (some i) j = 0
      rw [sub_eq_zero,he]
      change lift (std L) (proj (std L) (u i k.castSucc)) = u i k.castSucc
      rw [hproj]
      unfold u
      rw [pack_apply]
      rfl
    exact sub_eq_zero.mp (hs' hv)
  intro i
  cases i with
  | none =>
    have ha : gl 4 ∈ (H L).comap (proj (std L)) := by
      rw [h4,Submodule.mem_comap]
      change proj (std L) (lift (std L) x) ∈ _
      rw [proj_lift]
      exact xH
    have hb : gl 4 ∉ steps G a 2 none 1 :=
      gl.linearIndependent.notMem_span_image (s := {j | j.val < 4}) (by decide)
    have hn : steps G a 2 none 1 < (H L).comap (proj (std L)) ⊔ steps G a 2 none 1 :=
      lt_of_le_not_ge le_sup_right (fun h => hb (h (Submodule.mem_sup_left ha)))
    apply Submodule.eq_top_of_finrank_eq
    have hm := Submodule.finrank_lt_finrank_of_lt hn
    rw [middle] at hm
    apply le_antisymm (Submodule.finrank_le _)
    rw [finrank_pi,Fintype.card_fin]
    exact hm
  | some i =>
    apply top_unique
    intro v _
    apply project_sum
    change proj (std L) v ∈ H L ⊔ (flag (G (some i)) 4).map (proj (std L))
    rw [fits_map hf i 4 le_rfl,show flag (g i) 4 = ⊤ from Controls.last g i,sup_top_eq]
    exact Submodule.mem_top

/-- Quotienting by the common line loses no solution plane. -/
lemma fits_unique (hf : Fits A g G) (h : Solution g boxes 2 P)
    (hs : solutions g boxes 2 = {P}) :
    solutions G a 2 = {P.comap (proj A)} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨fits_solution hf h,?_⟩
  intro Q hQ
  have hq : finrank L Q = 3 := hQ.1
  have h0 : steps G a 2 none 0 = (proj A).ker := by
    rw [← Submodule.comap_bot]
    apply Submodule.eq_of_le_of_finrank_le (fits_line hf ⊥)
    rw [dim_preimage,finrank_bot,steps_dim G a rfl]
    exact le_rfl
  have hk : (proj A).ker ≤ Q := by
    rw [← h0]
    have he : Q ⊓ steps G a 2 none 0 = steps G a 2 none 0 := by
      apply Submodule.eq_of_le_of_finrank_le inf_le_right
      rw [steps_dim G a rfl]
      exact hQ.2 none 0
    exact inf_eq_right.mp he
  let R := Q.map (proj A)
  have he : R.comap (proj A) = Q := by
    rw [show R = Q.map (proj A) by rfl,Submodule.comap_map_eq,sup_eq_left.mpr hk]
  have hr : finrank L R = 2 := by
    have hm := dim_preimage A R
    rw [he,hq] at hm
    omega
  have hR : R ∈ solutions g boxes 2 := by
    refine ⟨hr,?_⟩
    intro i j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · have hsup : (R ⊔ steps g boxes 2 i 0).comap (proj A) = Q ⊔ steps G a 2 (some i) 0 := by
        unfold R
        rw [← fits_step hf,← Submodule.map_sup,Submodule.comap_map_eq,
            sup_eq_left.mpr (hk.trans le_sup_left)]
      have hr5 := Submodule.finrank_sup_add_finrank_inf_eq Q (steps G a 2 (some i) 0)
      have hr4 := Submodule.finrank_sup_add_finrank_inf_eq R (steps g boxes 2 i 0)
      have ik : 1 ≤ finrank L ↥(Q ⊓ steps G a 2 (some i) 0) := hQ.2 (some i) 0
      rw [← hsup,dim_preimage,hq,show finrank L (steps G a 2 (some i) 0) = 2 from
        steps_dim G a rfl (some i) 0] at hr5
      rw [hr,show finrank L (steps g boxes 2 i 0) = 2 from steps_dim g boxes rfl i 0] at hr4
      exact show 1 ≤ finrank L ↥(R ⊓ steps g boxes 2 i 0) by omega
    rw [last,inf_top_eq,hr]
    exact le_rfl
  rw [hs] at hR
  exact he.symm.trans (congrArg (fun P : Submodule L (V L) => P.comap (proj A))
    (Set.mem_singleton_iff.mp hR))

variable {K : Type*} [Field K] [Algebra K L]

/-- The 65 previous parameters, a free 5-by-5 frame for the line input,
16 coefficients for the lifts and 20 for the final columns. -/
abbrev J3 := J ⊕ (Fin 5 × Fin 5) ⊕ (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 5)
def part (t : J3 → L) (i : J) : L := t (.inl i)
def base (t : J3 → L) (i j : Fin 5) : L := t (.inr (.inl (i,j)))
def line (t : J3 → L) (i j : Fin 4) : L := t (.inr (.inr (.inl (i,j))))
def more (t : J3 → L) (i : Fin 4) (k : Fin 5) : L := t (.inr (.inr (.inr (i,k))))
def raw (t : J3 → L) (g : Controls.G L) (i : Fin 4) : Fin 5 → U5 L :=
  pack (fun j => Fin.cons (line t i j) (g i j)) (more t i)

variable {t : J3 → L} {B : V L ≃ₗ[L] V L}

/-- Coordinatewise differentiation commutes with a constant change of basis. -/
lemma commute {n : ℕ} (D : Der K L) (f : (Fin n → L) ≃ₗ[L] (Fin n → L))
    (h : ∀ i j, D (f (Pi.basisFun L (Fin n) i) j) = 0) (v : Fin n → L) :
    D ∘ f v = f (D ∘ v) := by
  have he : (connection (Fin n) D).endDerivative f.toLinearMap = 0 := by
    apply (Pi.basisFun L (Fin n)).ext
    intro i
    have hv : (connection (Fin n) D).vec (Pi.basisFun L (Fin n) i) = 0 := by
      ext k
      change D ((Pi.basisFun L (Fin n) i) k) = 0
      rw [Pi.basisFun_apply,Pi.single_apply]
      split <;> simp
    change (connection _ D).vec (f (Pi.basisFun L _ i)) - f ((connection _ D).vec _) = 0
    rw [hv,map_zero,sub_zero]
    exact funext (h i)
  exact sub_eq_zero.mp (LinearMap.congr_fun he v)

lemma freeze4 (D : Der K L)
    (hb : ∀ i, B (Pi.basisFun L (Fin 4) i) = b (part t) i)
    (hg : ∀ i j, g i j = B (cols (part t) i j))
    (hs : ∀ j, D (part t j) = 0) (i j k) : D (g i j k) = 0 := by
  have hr : D (root (part t)) = 0 := hs _
  have hc (i j k) : D (coeff (part t) i j k) = 0 := hs _
  have ht (i j k) : D (tail (part t) i j k) = 0 := hs _
  have he (i j) : D ∘ early (part t) i j = 0 := by
    ext k
    fin_cases i <;> fin_cases k <;> simp [early,inside,Derivation.leibniz,hr,hc]
  have hu (i j) : D ∘ cols (part t) i j = 0 := by
    fin_cases j
    · exact he i 0
    · exact he i 1
    · exact funext (ht i 0)
    · exact funext (ht i 1)
  have hh (i j) : D (B (Pi.basisFun L (Fin 4) i) j) = 0 := by
    rw [hb]
    exact hs _
  rw [hg]
  change (D ∘ B (cols (part t) i j)) k = 0
  rw [commute D B hh,hu,map_zero]
  rfl

lemma raw_free (hs : Function.Surjective (parameterMap K t))
    (hb : ∀ i, B (Pi.basisFun L (Fin 4) i) = b (part t) i)
    (hg : ∀ i j, g i j = B (cols (part t) i j)) (i) : LinearIndependent L (raw t g i) := by
  apply independent5 (std L) (g i)
  · intro j
    unfold raw
    rw [pack_apply]
    exact drop (std L) _ _
  intro u hu
  refine free_column (K := K) 4 ?_ u hu
  intro v
  let y : J3 → L := Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (fun p => v p.2)))
  obtain ⟨D,hD⟩ := hs y
  have he (j k) : D (raw t g i (Fin.castSucc j) k) = 0 := by
    unfold raw
    rw [pack_apply]
    cases k using Fin.cases with
    | zero => exact congrFun hD (.inr (.inr (.inl (i,j))))
    | succ k =>
      rw [Fin.cons_succ]
      exact freeze4 D hb hg (fun j => congrFun hD (.inl j)) _ _ _
  refine ⟨D,fun j k => ?_⟩
  split
  · rename_i hj
    rw [hj]
    exact congrFun hD (.inr (.inr (.inr (i,k))))
  · exact he ⟨j.val,by omega⟩ k

lemma make5 (hs : Function.Surjective (parameterMap K t))
    (hb : ∀ i, B (Pi.basisFun L (Fin 4) i) = b (part t) i)
    (hg : ∀ i j, g i j = B (cols (part t) i j)) :
    ∃ (A : B5 L) (G : G5 L), Fits A g G ∧
      (∀ i, A (Pi.basisFun L (Fin 5) i) = base t i) ∧
      (∀ i, G none i = base t i) ∧
      (∀ i j, G (some i) j = A (raw t g i j)) := by
  have hi : LinearIndependent L (base t) :=
    free_matrix hs (fun p => .inr (.inl p)) (by intro p q he;simpa using he)
      (fun _ _ => rfl)
  let F := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  let A : B5 L := (Pi.basisFun L (Fin 5)).equiv F (Equiv.refl _)
  have ha (i) : A (Pi.basisFun L (Fin 5) i) = base t i := by
    unfold A
    rw [Basis.equiv_apply]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi (by simp)) _
  let G : G5 L := Option.elim' F (fun i =>
    (basisOfLinearIndependentOfCardEqFinrank (raw_free hs hb hg i) (by simp)).map A)
  have hn (i) : G none i = base t i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi (by simp)) i
  have he (i j) : G (some i) j = A (raw t g i j) := by
    change ((basisOfLinearIndependentOfCardEqFinrank (raw_free hs hb hg i) (by simp)).map A) j = _
    rw [Basis.map_apply,coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨A,G,⟨?_,?_⟩,ha,hn,he⟩
  · rw [hn,← ha]
    change forget (A.symm (A _)) = _
    rw [A.symm_apply_apply]
    ext k
    change Pi.basisFun L (Fin 5) 0 k.succ = 0
    simp [Pi.basisFun_apply]
  intro i j
  rw [he,raw,pack_apply,drop]

/-- The fifth input is itself the ambient frame. Freezing it freezes
its coordinates, so a stationary lifted tuple descends to a stationary
tuple of four frames in the quotient. -/
lemma stationary5 [CharZero L]
    (hb : ∀ i, B (Pi.basisFun L (Fin 4) i) = b (part t) i)
    (hg : ∀ i j, g i j = B (cols (part t) i j))
    (hp : ∀ i, steps g boxes 2 i 0 = (W (root (part t)) i).map B.toLinearMap)
    (ha : ∀ i, A (Pi.basisFun L (Fin 5) i) = base t i)
    (hn : ∀ i, G none i = base t i)
    (he : ∀ i j, G (some i) j = A (raw t g i j))
    (D : Der K L) (hD : parameterMap K (flagEntries G) D = 0) (hex : extra K B D = 0) :
    parameterMap K t D = 0 := by
  have hbase (i j) : D (base t i j) = 0 := by
    rw [← hn]
    exact congrFun hD (none,i,j)
  have hcol (i j) : D ∘ raw t g i j = 0 := by
    apply A.injective
    rw [← commute D A (by intro i j;rw [ha];exact hbase i j),← he,map_zero]
    exact funext (fun k => congrFun hD (some i,j,k))
  have h4 (i j) : D ∘ Fin.cons (α := fun _ : Fin 5 => L) (line t i j) (g i j) = 0 := by
    have h' := hcol i (Fin.castSucc j)
    rwa [raw,pack_apply] at h'
  have hstat : parameterMap K (flagEntries g) D = 0 := by
    funext p
    exact congrFun (h4 p.1 p.2.1) p.2.2.succ
  have hpart := stationary hb hg hp D hstat hex
  funext i
  rcases i with j | (⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩))
  · exact congrFun hpart j
  · exact hbase i j
  · exact congrFun (h4 i j) 0
  · exact congrFun (hcol i 4) j

lemma divisor5 [CharZero K] (hs : Function.Surjective (parameterMap K t))
    (hb : ∀ i, B (Pi.basisFun L (Fin 4) i) = b (part t) i)
    (hg : ∀ i j, g i j = B (cols (part t) i j))
    (hp : ∀ i, steps g boxes 2 i 0 = (W (root (part t)) i).map B.toLinearMap)
    (ha : ∀ i, A (Pi.basisFun L (Fin 5) i) = base t i)
    (hn : ∀ i, G none i = base t i)
    (he : ∀ i j, G (some i) j = A (raw t g i j)) :
    Divisorial K G := by
  let _ : CharZero L := Algebra.charZero_of_charZero K L
  have hr := rank_bound hs (flagEntries G) (extra K B) (stationary5 hb hg hp ha hn he)
  have hcard : Fintype.card J3 = 126 := by simp [J3,J]
  rw [hcard] at hr
  unfold Divisorial
  rw [← parameterMap_finrank K]
  have hdim : finrank L (I → End L (U5 L)) = 125 := by
    rw [finrank_pi_fintype]
    simp [I, End, U5, finrank_linearMap]
  rw [hdim]
  exact Nat.le_of_succ_le_succ hr

variable (K) in
theorem full_example3 [CharZero K] (hs : AlgebraicIndependent K t) :
    ∃ (G : G5 L) (P : Submodule L (U5 L)) (h : Solution G a 2 P),
      Shape a 5 2 ∧ Positive L a 5 2 ∧ Divisorial K G ∧
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries G)))).toNat = 124 ∧
      solutions G a 2 = {P} ∧ (solutions G a 2).Finite ∧ Critical P (steps G a 2) ∧
      (∃ ω B, Normal P (steps G a 2) ω ∧ Represents ω B ∧ 2 ≤ finrank L (shared B) ∧ shared B ≤ P) ∧
      Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) ∧
      ∀ Q, ∀ hq : Solution G a 2 Q, Q ≠ P →
        ¬Critical Q (steps G a 2) ∧ Nonempty (hq.fiberRing ≃ₐ[L] L) := by
  have hd := parameterMap_surjective hs
  have hd4 : Function.Surjective (parameterMap K (part t)) := by
    intro v
    obtain ⟨D,hD⟩ := hd (Sum.elim v 0)
    exact ⟨D,funext fun j => congrFun hD (.inl j)⟩
  obtain ⟨B,hb⟩ := ambient hd4
  obtain ⟨g,hg,hp⟩ := choose_frames hd4 B
  obtain ⟨h4,hs4,hc4⟩ := properties hp
  obtain ⟨A,G,hf,ha,hn,he⟩ := make5 hd hb hg
  have d := divisor5 hd hb hg hp ha hn he
  have h := fits_solution hf h4
  have hc := fits_critical hf h4 hc4 d
  have w := positive3 L
  have hfin := (schubert_fiber shape3 w d (by decide)).1
  refine ⟨G,_,h,shape3,w,d,?_,fits_unique hf h4 hs4,hfin,hc,?_,divisor_fiber shape3 w d (by decide) h hc⟩
  · have hk := critical_defect shape3 d h hc
    simp [I] at hk
    omega
  · obtain ⟨ω,M,rep,hdim,hall⟩ := generic_shared shape3 w d h hc
    exact ⟨ω,M,(hall _ h hc).1,rep,hdim,(hall _ h hc).2⟩

abbrev FunctionField3 (K : Type*) [Field K] := FractionRing (MvPolynomial J3 K)

end Three

open Three in
/-- One line condition and four single boxes on Gr(3,5) have a critical
divisorial fiber over a geometric generic point, with a unique solution. -/
theorem nonvacuous3 (K : Type*) [Field K] [CharZero K] :
    let L := AlgebraicClosure (FunctionField3 K)
    ∃ (G : G5 L) (P : Submodule L (U5 L)) (h : Solution G a 2 P),
      Shape a 5 2 ∧ Positive L a 5 2 ∧ Divisorial K G ∧
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries G)))).toNat = 124 ∧
      solutions G a 2 = {P} ∧ (solutions G a 2).Finite ∧ Critical P (steps G a 2) ∧
      (∃ ω B, Normal P (steps G a 2) ω ∧ Represents ω B ∧ 2 ≤ finrank L (shared B) ∧ shared B ≤ P) ∧
      Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) ∧
      ∀ Q, ∀ hq : Solution G a 2 Q, Q ≠ P →
        ¬Critical Q (steps G a 2) ∧ Nonempty (hq.fiberRing ≃ₐ[L] L) := by
  intro L
  let f := IsScalarTower.toAlgHom K (MvPolynomial J3 K) (FunctionField3 K)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let g := IsScalarTower.toAlgHom K (FunctionField3 K) L
  have hg : Function.Injective g := FaithfulSMul.algebraMap_injective _ _
  exact full_example3 K (((MvPolynomial.algebraicIndependent_X J3 K).map (f := f) hf.injOn).map
    (f := g) hg.injOn)

end ThreePlane.Cover.Controls

