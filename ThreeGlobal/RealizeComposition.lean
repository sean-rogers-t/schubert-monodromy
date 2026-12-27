module

public import ThreeGlobal.RealizeInterval

/-!
# Geometric fibers of the four-rectangle construction

For any frames in the specified open position the full Schubert
solution set is a disjoint union of inner solution sets indexed by the
outer four-plane solutions. The bijection remembers the actual planes.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame Module Submodule

variable {L ι : Type} [Field L] {n k m N u : ℕ}

abbrev Space (L : Type) [Field L] (n N : ℕ) := Submodule L (Fin (n+(N+N)) → L)
abbrev Frames (L ι : Type) [Field L] (n N : ℕ) := Fin 4 ⊕ ι → Frame L (Fin (n+(N+N)))

def inputs (g : Frames L ι n N) (i : Fin 4) : Space L n N :=
  if i.val < 2 then flag (g (.inl i)) N else flag (g (.inl i)) (n+N)

def projected (g : Frames L ι n N) (u : ℕ) (A : Space L n N) (i : ι) (t : ℕ) :=
  interval A (residual (inputs g)) (flag (g (.inr i)) (((N-u)+(N-u))+t))

/-- Conditions on a plane inside the common residual space. -/
structure Inside (g : Frames L ι n N) (a : ι → Fin k → ℕ) (m u : ℕ)
    (A D : Space L n N) : Prop where
  le : D ≤ residual (inputs g)
  dim : finrank L D = k
  rows : ∀ i j, j.val + 1 ≤ finrank L ↥(D ⊓ projected g u A i (prescribedPivots m (a i) j))

/-- Open conditions needed for the incidence equivalence. -/
structure Regular (g : Frames L ι n N) (u : ℕ) : Prop where
  pos : Position (inputs g)
  good : ∀ A, Outside (inputs g) u A → ∀ i,
    Disjoint A (flag (g (.inr i)) (((N-u)+(N-u))+n))

variable {g : Frames L ι n N} {A D H : Space L n N} {a : ι → Fin k → ℕ}

theorem base_iff : Base (inputs g) k u H ↔ finrank L H = k+(u+u) ∧ Hits g k u H := by
  constructor
  · intro hit
    refine ⟨hit.dim,fun i lt => ?_,fun i ge => ?_⟩
    · have low := hit.low i lt
      rwa [inputs,ite_eq_left lt] at low
    have high := hit.high i ge
    rwa [inputs,ite_eq_right ge] at high
  rintro ⟨dim,low,high⟩
  exact ⟨dim,fun i lt => by rw [inputs,ite_eq_left lt]; exact low i lt,
    fun i ge => by rw [inputs,ite_eq_right ge]; exact high i ge⟩

variable [Fintype ι]

theorem Regular.rank (reg : Regular g u) (s : Shape a n m)
    (out : Outside (inputs g) u A) (le : D ≤ residual (inputs g)) (i : ι) (j : Fin k) :
    finrank L ↥((A ⊔ D) ⊓ flag (g (.inr i)) (((N-u)+(N-u))+prescribedPivots m (a i) j)) =
    finrank L ↥(D ⊓ projected g u A i (prescribedPivots m (a i) j)) := by
  apply lift_rank (reg.pos.split.mono_left out.le) le
  apply (reg.good A out i).mono_right
  apply flag_mono
  unfold prescribedPivots
  have := s.size
  omega

theorem Regular.decompose (reg : Regular g u) (s : Shape a n m) (le : u ≤ N)
    (sol : Solution g (parts a m N u) (width m N u) H) :
    Outside (inputs g) u (H ⊓ large (inputs g)) ∧
    Inside g a m u (H ⊓ large (inputs g)) (H ⊓ residual (inputs g)) ∧
    H = (H ⊓ large (inputs g)) ⊔ (H ⊓ residual (inputs g)) := by
  obtain ⟨dim,hits,rows⟩ := (solution_iff s le g H).mp sol
  obtain ⟨out,dimD,eq⟩ := (base_iff.mpr ⟨dim,hits⟩).factor reg.pos
  refine ⟨out,⟨inf_le_right,dimD,fun i j => ?_⟩,eq⟩
  rw [← reg.rank s out inf_le_right,← eq]
  exact rows i j

theorem Regular.compose (reg : Regular g u) (s : Shape a n m) (le : u ≤ N)
    (out : Outside (inputs g) u A) (inn : Inside g a m u A D) :
    Solution g (parts a m N u) (width m N u) (A ⊔ D) := by
  obtain ⟨dim,hits⟩ := base_iff.mp (out.base reg.pos inn.le inn.dim)
  refine (solution_iff s le g _).mpr ⟨dim,hits,fun i j => ?_⟩
  rw [reg.rank s out inn.le]
  exact inn.rows i j

abbrev Outer (g : Frames L ι n N) (u : ℕ) := {A // Outside (inputs g) u A}
abbrev Inner (g : Frames L ι n N) (a : ι → Fin k → ℕ) (m u : ℕ) (A : Outer g u) :=
  {D // Inside g a m u A.val D}

omit [Fintype ι] in
theorem Regular.join_injective (reg : Regular g u) (a : ι → Fin k → ℕ) (m : ℕ) :
    Function.Injective (fun x : Σ A : Outer g u, Inner g a m u A => x.1.val ⊔ x.2.val) := by
  rintro ⟨A,D⟩ ⟨B,E⟩ eq
  have first (P : Outer g u) (b : Inner g a m u P) :
      (P.val ⊔ b.val) ⊓ large (inputs g) = P.val :=
    direct_inf P.property.le (reg.pos.split.mono_right b.property.le)
  have second (P : Outer g u) (b : Inner g a m u P) :
      (P.val ⊔ b.val) ⊓ residual (inputs g) = b.val := by
    rw [sup_comm]
    exact direct_inf b.property.le (reg.pos.split.symm.mono_right P.property.le)
  change A.val ⊔ D.val = B.val ⊔ E.val at eq
  have ab : A = B := Subtype.ext (by rw [← first A D,eq,first])
  subst B
  have de : D = E := Subtype.ext (by rw [← second A D,eq,second])
  subst E
  rfl

def Regular.equiv (reg : Regular g u) (s : Shape a n m) (le : u ≤ N) :
    (Σ A : Outer g u, Inner g a m u A) ≃ ↥(solutions g (parts a m N u) (width m N u)) :=
  Equiv.ofBijective (fun x => ⟨x.1.val ⊔ x.2.val,reg.compose s le x.1.property x.2.property⟩)
    ⟨fun _ _ h => reg.join_injective a m (congrArg Subtype.val h),by
      rintro ⟨H,h⟩
      obtain ⟨out,inn,eq⟩ := reg.decompose s le h
      exact ⟨⟨⟨_,out⟩,⟨_,inn⟩⟩,Subtype.ext eq.symm⟩⟩

end ThreePlane.Exchange.Realize
