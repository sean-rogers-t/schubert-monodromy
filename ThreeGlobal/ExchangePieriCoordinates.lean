module

public import ThreeGlobal.ExchangePieriRows

/-!
# Reading the two solutions in annihilator coordinates

Project onto each marked pair of coordinates in the moving basis.
The first bᵢ columns project to zero and the first λᵢ,₁ + 1 project
to one line. These are exactly the rank conditions of the transposed
partitions for both kernels.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double.Four

open Module ThreePlane.Frame ThreePlane.Duality Matrix

variable {E ι : Type} [Field E] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m} (t : Four s)
    (e : (Fin n → E) ≃ₗ[E] (Fin n → E))

def read (b : Bool) : (Fin n → E) →ₗ[E] (Bool → E) where
  toFun x j := e.symm x (t.axis b j)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem read_surjective (b : Bool) : Function.Surjective (t.read e b) := by
  intro y
  let v : Fin n → E := fun r => if r = t.axis b false then y false else y true
  refine ⟨e v,?_⟩
  change (fun j => e.symm (e v) (t.axis b j)) = y
  rw [e.symm_apply_apply]
  funext j
  cases j <;> simp [v,(t.axis_ne b).symm]

def plane (b : Bool) := LinearMap.ker (t.read e b)

theorem dim (b : Bool) : finrank E (t.plane e b) = m := by
  have h := (t.read e b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (t.read_surjective e b),finrank_top,
    finrank_pi,finrank_pi,Fintype.card_bool,Fintype.card_fin] at h
  have := s.size
  unfold plane
  omega

theorem different : t.plane e false ≠ t.plane e true := by
  let u : Fin n → E := Pi.single (t.axis false false) 1
  have w : e u ∈ t.plane e true := by
    apply LinearMap.mem_ker.mpr
    funext j
    change e.symm (e u) (t.axis true j) = 0
    rw [e.symm_apply_apply]
    exact Pi.single_eq_of_ne (show t.axis true j ≠ t.axis false false from t.axis_other true j false) _
  intro eq
  rw [← eq] at w
  have h := congrFun (LinearMap.mem_ker.mp w) false
  change e.symm (e u) (t.axis false false) = 0 at h
  rw [e.symm_apply_apply] at h
  simp only [u,Pi.single_eq_same] at h
  exact one_ne_zero h

def form (b : Bool) (z : E) : (Fin n → E) →ₗ[E] E where
  toFun x := t.read e b x false + z * t.read e b x true
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem proper (b : Bool) (z : E) : LinearMap.ker (t.form e b z) < ⊤ := by
  obtain ⟨x,hx⟩ := t.read_surjective e b (Pi.single false 1)
  refine lt_top_iff_ne_top.mpr (fun eq => ?_)
  have h := LinearMap.mem_ker.mp (show x ∈ LinearMap.ker (t.form e b z) from
    eq.symm ▸ Submodule.mem_top)
  change t.read e b x false + z * t.read e b x true = 0 at h
  simp [hx] at h

variable (g : ι → Frame E (Fin n))

theorem solved (b : Bool)
    (zero : ∀ i (c : Fin n), c.val < a i 1 → ∀ j, e.symm (g i c) (t.axis b j) = 0)
    (line : ∀ i, ∃ z : E, ∀ c : Fin n, c.val ≤ a i 0 →
      e.symm (g i c) (t.axis b false) + z * e.symm (g i c) (t.axis b true) = 0) :
    Solution g (fun i => transpose m (a i)) 2 (t.plane e b) := by
  refine ⟨t.dim e b,fun i j => ?_⟩
  by_cases h2 : j.val < a i 1
  · have eq : transpose m (a i) j = 2 := le_antisymm (transpose_bound ..)
      ((lt_transpose_iff (s.rows i) 1 j).mpr h2)
    have p : prescribedPivots 2 (transpose m (a i)) j = j.val + 1 := by
      rw [prescribedPivots,eq]
      omega
    have l : steps g (fun i => transpose m (a i)) 2 i j ≤ t.plane e b := by
      rw [steps,p]
      apply Submodule.span_le.mpr
      rintro _ ⟨c,hc,rfl⟩
      change c.val < j.val+1 at hc
      exact LinearMap.mem_ker.mpr (funext (zero i c (by omega)))
    rw [inf_eq_right.mpr l,steps_dim _ _ (transpose_shape s).size,p]
  by_cases h1 : j.val < a i 0
  · have eq : transpose m (a i) j = 1 := by
      have lo := (lt_transpose_iff (s.rows i) 0 j).mpr h1
      have hi := mt (lt_transpose_iff (s.rows i) 1 j).mp h2
      simp only [Fin.val_one,Fin.val_zero] at *
      omega
    have p : prescribedPivots 2 (transpose m (a i)) j = j.val + 2 := by
      rw [prescribedPivots,eq]
      omega
    obtain ⟨z,hz⟩ := line i
    let F := steps g (fun i => transpose m (a i)) 2 i j
    have l : t.plane e b ⊔ F ≤ LinearMap.ker (t.form e b z) := by
      apply sup_le
      · intro x hx
        have h := LinearMap.mem_ker.mp hx
        apply LinearMap.mem_ker.mpr
        change t.read e b x false + z * t.read e b x true = 0
        simp [h]
      unfold F
      rw [steps,p]
      apply Submodule.span_le.mpr
      rintro _ ⟨c,hc,rfl⟩
      change c.val < j.val+2 at hc
      exact LinearMap.mem_ker.mpr (hz c (by omega))
    have small := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt l (t.proper e b z))
    rw [finrank_top,finrank_pi,Fintype.card_fin] at small
    have d := Submodule.finrank_sup_add_finrank_inf_eq (t.plane e b) F
    have eF : finrank E F = j.val + 2 := (steps_dim _ _ (transpose_shape s).size i j).trans p
    rw [eF,t.dim] at d
    have := s.size
    change j.val + 1 ≤ finrank E ↥(t.plane e b ⊓ F)
    omega
  have none := mt (lt_transpose_iff (s.rows i) 0 j).mp h1
  exact Opposite.empty_step g (transpose_shape s).size (t.dim e b) i j (by
    simpa using none)

end ThreePlane.Compute.Pieri.Double.Four
