module

public import ThreePlane.Critical
public import ThreePlane.Conormal
public import ThreePlane.Stabilizer

/-!
An algebraic obstruction to an order-three contact. No analytic power
coordinates occur in this argument. A putative extension modulo t³ of
the plane velocity forces the commutator trace identities.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The coefficientwise lifting equations for (1 + tX + t²Z)H.
At an exact rank, each v in the kernel admits a lift v + tw + t²z.
Eliminating z gives the final membership condition. -/
def SecondLift (H : Submodule F V) (P : Submodule F V) (X Z : End F V) : Prop :=
  ∀ v ∈ H ⊓ P, ∃ w ∈ H, X v + w ∈ P ∧ Z v + X w ∈ H ⊔ P

/-- The derivative of X in a connection is F-linear. -/
def Connection.endDerivative (D : Connection F V) (X : End F V) : End F V where
  toFun v := D.vec (X v) - X (D.vec v)
  map_add' x y := by simp only [map_add]; abel
  map_smul' a x := by
    change D.vec (X (a • x)) - X (D.vec (a • x)) = a • (D.vec (X x) - X (D.vec x))
    rw [map_smul, D.rule, D.rule, map_add, map_smul, map_smul, smul_sub]
    abel

/-- The correction matrix common to every flag and every row. -/
def correction (D : Connection F V) (X Z : End F V) (c : F) : End F V :=
  -D.endDerivative X - c • (X * X - (Z + Z))

variable {H P : Submodule F V} {U : ι → J → Submodule F V} {X Z Y : End F V}

/-- The mixed differential identity for a single subspace. -/
theorem SecondLift.mixed (hz : SecondLift H P X Z)
    (ht : ∀ x ∈ H ⊓ P, X x ∈ H ⊔ P) (hy : ∀ x ∈ H, Y x ∈ H)
    {D : Connection F V} {c : F} (hdH : D.Moves H (c • X)) (hdP : D.Moves P Y) :
    ∀ v ∈ H ⊓ P, (correction D X Z c - (X * Y - Y * X)) v ∈ H ⊔ P := by
  intro v hv
  obtain ⟨w, hw, hu, hq⟩ := hz v hv
  have hp : D.vec (X v + w) - Y (X v + w) ∈ H ⊔ P :=
    (le_sup_right : P ≤ H ⊔ P) (hdP _ hu)
  have hh : D.vec w - c • X w ∈ H ⊔ P :=
    (le_sup_left : H ≤ H ⊔ P) (hdH _ hw)
  have hyw : Y w ∈ H ⊔ P := (le_sup_left : H ≤ H ⊔ P) (hy w hw)
  have hv' : D.vec v - Y v - c • (X v + w) ∈ H ⊓ P := by
    refine ⟨?_, P.sub_mem (hdP _ hv.2) (P.smul_mem _ hu)⟩
    have hvH : D.vec v - c • X v ∈ H := hdH _ hv.1
    rw [smul_add, show D.vec v - Y v - (c • X v + c • w) =
      (D.vec v - c • X v) - Y v - c • w by abel]
    exact H.sub_mem (H.sub_mem hvH (hy _ hv.1)) (H.smul_mem _ hw)
  have hx := ht _ hv'
  have hq' := (H ⊔ P).smul_mem c hq
  have hAll := (H ⊔ P).sub_mem ((H ⊔ P).add_mem ((H ⊔ P).add_mem
    ((H ⊔ P).sub_mem hh hp) hx) ((H ⊔ P).add_mem hq' hq')) hyw
  convert hAll using 1
  simp only [correction, Connection.endDerivative, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
    mul_apply_eq_comp, map_add, map_sub, map_smul, smul_add, smul_sub]
  abel


variable [FiniteDimensional F V] [Fintype ι]

omit [FiniteDimensional F V] [Fintype ι] in
theorem CriticalAt.vertical {X : End F V} (hx : CriticalAt H U X)
    (i : ι) (j : J) : ∀ v ∈ H ⊓ U i j, X v ∈ H ⊔ U i j := by
  intro x hv
  simpa using hx.1 i j x hv

/-- A second lift makes the commutators invisible to the target normal.
The scalar c and connection D are fixed simultaneously for all rows. -/
theorem CriticalAt.commutator (hx : CriticalAt H U X)
    (m : DivisorMotion H U) (h : Expected H U)
    (hz : ∀ i j, SecondLift H (U i j) X Z)
    {ω : Dual F (ι → End F V)} (hn : Normal H U ω)
    (S : ι → End F V) (hs : ∀ i, ∀ v ∈ H, S i v ∈ H) :
    ω (fun i => X * S i - S i * X) = 0 := by
  obtain ⟨D, c, hdH, hdP⟩ := hx.stabilizer_lift m h S hs
  apply hn.2 (correction D X Z c)
  exact fun i j => (hz i j).mixed (hx.vertical i j) (hs i) hdH (hdP i j)


theorem CriticalAt.preserve_shared (hx : CriticalAt H U X)
    (m : DivisorMotion H U) (h : Expected H U)
    (hz : ∀ i j, SecondLift H (U i j) X Z)
    {ω : Dual F (ι → End F V)} (hn : Normal H U ω)
    {A : ι → End F V} (a : Represents ω A) :
    (shared A).map X ≤ H := by
  classical
  refine (trace_stabilizer_iSup (H := H) (X := X) (B := A) ?_ ?_).2
  · intro i Y hy
    have hs : ∀ j : ι, ∀ v ∈ H, (if j = i then Y else 0 : End F V) v ∈ H := by
      intro j v hv
      split
      · exact hy (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
      · simp
    have ht := hn.2 0 _ (stabilizer_joint hs)
    rw [a _, Finset.sum_eq_single i] at ht
    · change LinearMap.trace F V ((A i).comp Y) = 0
      simpa using ht
    · intro j _ hj
      simp [hj]
    · simp
  · intro i Y hy
    have hs : ∀ j : ι, ∀ v ∈ H, (if j = i then Y else 0 : End F V) v ∈ H := by
      intro j v hv
      split
      · exact hy (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
      · simp
    have ht := hx.commutator m h hz hn _ hs
    rw [a _, Finset.sum_eq_single i] at ht
    · change LinearMap.trace F V ((A i).comp (X * Y - Y * X)) = 0
      simpa using ht
    · intro j _ hj
      simp [hj]
    · simp

end ThreePlane
