import ThreeGlobal

/- Independent consumer. The public statements in this namespace refer only to
   coordinate subspaces, explicit polynomial ideals, and field automorphisms. -/
noncomputable section
namespace Referee

open Module ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Blocks ThreePlane.Profile

variable {K ι I : Type} [Field K] {n m k : ℕ} {a : ι → Fin k → ℕ}

abbrev EntryX (ι : Type) (n : ℕ) := {t : ι × Fin n × Fin n // t.2.1 < t.2.2}
abbrev R (K ι : Type) [Field K] (n : ℕ) := MvPolynomial (EntryX ι n) K
abbrev F (K ι : Type) [Field K] (n : ℕ) := FractionRing (R K ι n)
abbrev E (K ι : Type) [Field K] (n : ℕ) := AlgebraicClosure (F K ι n)

def lowerCol (K ι : Type) [Field K] (n : ℕ) (i : ι) (j r : Fin n) : F K ι n :=
  if h : j < r then
    algebraMap (R K ι n) (F K ι n) (MvPolynomial.X ⟨(i,j,r),h⟩)
  else if j = r then 1 else 0

def cols (K ι : Type) [Field K] (n : ℕ) (i : ι) (j r : Fin n) : E K ι n :=
  algebraMap (F K ι n) (E K ι n) (lowerCol K ι n i j r)

abbrev Raw (m : ℕ) (a : ι → Fin k → ℕ) (c : ι → Fin n → Fin n → E K ι n) :=
  {H : Submodule (E K ι n) (Fin n → E K ι n) //
    finrank (E K ι n) H = k ∧ ∀ i j, j.val + 1 ≤
      finrank (E K ι n) ↥(H ⊓ Submodule.span (E K ι n)
        (c i '' {l : Fin n | l.val < m + (j.val + 1) - a i j}))}

def moves {c : ι → Fin n → Fin n → E K ι n} (σ : E K ι n ≃ₐ[F K ι n] E K ι n)
    (P Q : Raw m a c) : Prop :=
  ∀ v, v ∈ P.val ↔ (fun j => σ (v j)) ∈ Q.val

theorem cols_eq (K ι : Type) [Field K] (n : ℕ) :
    cols K ι n = fun i => ⇑(geometricCell K ι n i) := by
  funext i j r
  rw [geometricCell, ← cellMatrix_columns]
  by_cases h : j < r
  · simp [cols,lowerCol,cellMatrix,cellOver,h,cellVariables]
    rfl
  by_cases g : j = r <;> simp [cols,lowerCol,cellMatrix,h,g] <;> rfl

theorem moves_eq (σ : E K ι n ≃ₐ[F K ι n] E K ι n)
    (P Q : Raw m a (fun i => ⇑(geometricCell K ι n i))) :
    moves σ P Q ↔ geometricAction K n m a σ P = Q := by
  constructor
  · intro h
    apply Subtype.ext
    change conjugatePlane σ P.val = Q.val
    ext x
    rw [mem_conjugatePlane, h]
    simp
  · rintro rfl v
    change v ∈ P.val ↔ (fun j => σ (v j)) ∈ conjugatePlane σ P.val
    rw [mem_conjugatePlane]
    simp

abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev BlockIndex (I ι : Type) (k : ℕ) := I ⊕ (I × (I ⊕ (ι × Fin k)) × Fin 3)
abbrev PP (I ι : Type) (n k : ℕ) :=
  MvPolynomial (BlockIndex I ι k × Fin n × Fin n) (F ℚ ι n)

def varMatrix (u : BlockIndex I ι k) : M n (PP I ι n k) :=
  Matrix.of fun i j => MvPolynomial.X (u,i,j)

def mark (n m : ℕ) (a : ι → Fin k → ℕ) (i : ι) (j : Fin k) : M n (F ℚ ι n) :=
  Matrix.of fun r l =>
    if l.val < m + (j.val + 1) - a i j then lowerCol ℚ ι n i l r else 0

theorem mark_eq (n m : ℕ) (a : ι → Fin k → ℕ) : mark n m a = inputs ℚ n m a := by
  funext i j
  ext r l
  by_cases h : l < r
  · simp [mark,lowerCol,inputs,cut,cellMatrix,cellOver,h,cellVariables,prescribedPivots]
    rfl
  simp [mark,lowerCol,inputs,cut,cellMatrix,h,prescribedPivots]
  rfl

def differences {L : Type} [CommRing L] (P Q : M n L) : Set L :=
  Set.range (fun z : Fin n × Fin n => P z.1 z.2 - Q z.1 z.2)

def compareCols {L : Type} [CommRing L] (P Q S X Y : M n L) (b t : ℕ) : Set L :=
  differences (S * P) P ∪ differences (S * Q) Q ∪ differences S (P * X + Q * Y) ∪
    {S.trace + t - b}

def valid (n m : ℕ) (a : ι → Fin k → ℕ) (D : I → I → ℕ) : Prop :=
  let P : I → M n (PP I ι n k) := fun i => varMatrix (.inl i)
  let aux : I → (I ⊕ (ι × Fin k)) → Fin 3 → M n (PP I ι n k) :=
    fun i j u => varMatrix (.inr (i,j,u))
  Ideal.span (⋃ i : I, (differences (P i * P i) (P i) ∪ {(P i).trace - k}) ∪
    (⋃ j : I, compareCols (P i) (P j) (aux i (.inl j) 0)
      (aux i (.inl j) 1) (aux i (.inl j) 2) (k+k) (D i j)) ∪
    (⋃ l : ι, ⋃ j : Fin k, compareCols (P i) ((mark n m a l j).map MvPolynomial.C)
      (aux i (.inr (l,j)) 0) (aux i (.inr (l,j)) 1) (aux i (.inr (l,j)) 2)
      (k + (m + (j.val+1) - a l j)) (j.val+1))) ≠ ⊤

theorem valid_eq (D : I → I → ℕ) : valid n m a D = Occurs ℚ n m a D := by
  unfold valid
  rw [mark_eq]
  rfl

variable [Fintype ι] [CharZero K]

theorem table (K : Type) [Field K] [CharZero K] [Finite I]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (fit : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) (D : I → I → ℕ) :
    valid n m a D ↔ ∃ p : I → Raw m a (cols K ι n),
      ∀ i j, finrank (E K ι n) ↥((p i).val ⊓ (p j).val) = D i j := by
  rw [cols_eq,valid_eq,rational_test K (⟨hn,rows,fit,area⟩ : Shape a n m)]
  exact exists_congr fun _ => ⟨fun h i j => congrFun (congrFun h i) j,
    fun h => funext fun i => funext fun j => h i j⟩

def trio (n m : ℕ) (a : ι → Fin k → ℕ) (D : Fin 3 → Fin 3 → Fin (k+1)) : Prop :=
  valid n m a (fun i j => (D i j).val)

def pairs (n m : ℕ) (a : ι → Fin k → ℕ) : Set ℕ :=
  {t | ∃ D : Fin 3 → Fin 3 → Fin (k+1), trio n m a D ∧ (D 0 1).val = t}

def closedSet (n m : ℕ) (a : ι → Fin k → ℕ) (T : Set ℕ) : Prop :=
  T ⊆ pairs n m a ∧ k ∈ T ∧
    ∀ D : Fin 3 → Fin 3 → Fin (k+1), trio n m a D →
      (D 0 1).val ∈ T → (D 1 2).val ∈ T → (D 0 2).val ∈ T

theorem pairs_eq (s : Shape a n m) : pairs n m a = centers s := by
  ext t
  constructor
  · rintro ⟨D,hD,rfl⟩
    rw [trio,valid_eq,rational_test ℚ s] at hD
    obtain ⟨p,hp⟩ := hD
    exact (centers_iff ℚ s _).mpr ⟨p 0,p 1,congrFun (congrFun hp 0) 1⟩
  intro ht
  obtain ⟨P,Q,rfl⟩ := (centers_iff ℚ s _).mp ht
  let p : Fin 3 → Points ℚ ι n m a := ![P,Q,P]
  have hp (i j : Fin 3) : pattern p i j ∈ centers s :=
    (centers_iff ℚ s _).mpr ⟨p i,p j,rfl⟩
  let D := fun i j : Fin 3 =>
    (⟨pattern p i j,Nat.lt_succ_of_le (centers_bounds s (hp i j)).2⟩ : Fin (k+1))
  refine ⟨D,?_,rfl⟩
  rw [trio,valid_eq,rational_test ℚ s]
  exact ⟨p,rfl⟩

theorem closed_eq (s : Shape a n m) : closedSet n m a = Admissible s := by
  funext T
  simp only [closedSet, pairs_eq s, Admissible, trio, valid_eq]

def stable {c : ι → Fin n → Fin n → E K ι n} (B : Setoid (Raw m a c)) : Prop :=
  ∀ (σ : E K ι n ≃ₐ[F K ι n] E K ι n) (P Q U V : Raw m a c),
    moves σ P U → moves σ Q V → B.r P Q → B.r U V

theorem stable_eq (K ι : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    stable (c := fun i => ⇑(geometricCell K ι n i)) (m := m) (a := a) = Invariant := by
  funext B
  apply propext
  constructor
  · intro h σ P Q hPQ
    exact h σ P Q _ _ ((moves_eq σ P _).mpr rfl) ((moves_eq σ Q _).mpr rfl) hPQ
  intro h σ P Q U V hP hQ hPQ
  rw [← (moves_eq _ _ _).mp hP, ← (moves_eq _ _ _).mp hQ]
  exact h σ P Q hPQ

theorem lattice (K : Type) [Field K] [CharZero K]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (fit : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) :
    Nonempty (Raw m a (cols K ι n)) →
      Nonempty ({B : Setoid (Raw m a (cols K ι n)) // stable B} ≃o
        {T : Set ℕ // closedSet n m a T}) := by
  have s : Shape a n m := ⟨hn,rows,fit,area⟩
  rw [cols_eq,stable_eq,closed_eq s]
  rintro ⟨P⟩
  exact ⟨blockOrder s ⟨P.val,P.property⟩⟩

theorem primitive (K : Type) [Field K] [CharZero K]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (fit : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) :
    Nonempty (Raw m a (cols K ι n)) →
      ((∀ B : Setoid (Raw m a (cols K ι n)), stable B →
        (∀ P Q, B.r P Q → P = Q) ∨ (∀ P Q, B.r P Q)) ↔
        ∀ T, closedSet n m a T → T = {k} ∨ T = pairs n m a) := by
  have s : Shape a n m := ⟨hn,rows,fit,area⟩
  rw [cols_eq,stable_eq,closed_eq s,pairs_eq s]
  rintro ⟨P⟩
  exact primitive_iff s ⟨P.val,P.property⟩

theorem three (K : Type) [Field K] [CharZero K]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (fit : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m)
    (flags : Fintype.card ι ≤ 3) :
    (pairs n m a).ncard ≤ min k m / 3 + 1 ∧
    (∀ r t, r ∈ pairs n m a → t ∈ pairs n m a → r < t → r + 3 ≤ t) ∧
    (Fintype.card ι ≤ 2 → (pairs n m a).Subsingleton) ∧
    (min k m ≤ 5 → Nonempty (Raw m a (cols K ι n)) →
      ∀ p : Raw m a (cols K ι n) ≃ Raw m a (cols K ι n),
      ∃ σ : E K ι n ≃ₐ[F K ι n] E K ι n, ∀ x, moves σ x (p x)) := by
  have s : Shape a n m := ⟨hn,rows,fit,area⟩
  rw [cols_eq,pairs_eq s]
  refine ⟨rank_bound_three s flags, fun _ _ => centers_gap_three s flags,
    centers_single s, ?_⟩
  rintro small ⟨P⟩ p
  have hh := schubert_symmetric_three_flags (K := K) s ⟨P.val,P.property⟩ flags (by omega)
  obtain ⟨σ,hσ⟩ := hh.1 p
  exact ⟨σ,fun x => (moves_eq _ _ _).mpr (DFunLike.congr_fun hσ x)⟩

#print axioms table
#print axioms lattice
#print axioms primitive
#print axioms three

#check table
#check lattice
#check primitive
#check three

variable {J : Type}

abbrev Extended (I J ι : Type) (k : ℕ) := BlockIndex I ι k ⊕ (J × Option I)
abbrev Coeff (I J ι : Type) (n k : ℕ) :=
  MvPolynomial (Extended I J ι k × Fin n × Fin n) (F ℚ ι n)

def freeMatrix (u : Extended I J ι k) : M n (Coeff I J ι n k) :=
  Matrix.of fun i j => MvPolynomial.X (u,i,j)

def joint (n m : ℕ) (a : ι → Fin k → ℕ) (D : I → I → ℕ)
    (S : J → Finset I) (r : J → ℕ) : Prop :=
  let P : I → M n (Coeff I J ι n k) := fun i => freeMatrix (.inl (.inl i))
  let aux : I → (I ⊕ (ι × Fin k)) → Fin 3 → M n (Coeff I J ι n k) :=
    fun i j u => freeMatrix (.inl (.inr (i,j,u)))
  let T : J → M n (Coeff I J ι n k) := fun j => freeMatrix (.inr (j,none))
  let X : J → I → M n (Coeff I J ι n k) := fun j i => freeMatrix (.inr (j,some i))
  Ideal.span ((⋃ i : I, (differences (P i * P i) (P i) ∪ {(P i).trace - k}) ∪
    (⋃ j : I, compareCols (P i) (P j) (aux i (.inl j) 0)
      (aux i (.inl j) 1) (aux i (.inl j) 2) (k+k) (D i j)) ∪
    (⋃ l : ι, ⋃ j : Fin k, compareCols (P i) ((mark n m a l j).map MvPolynomial.C)
      (aux i (.inr (l,j)) 0) (aux i (.inr (l,j)) 1) (aux i (.inr (l,j)) 2)
      (k + (m + (j.val+1) - a l j)) (j.val+1))) ∪
    (⋃ j, (differences (T j * T j) (T j) ∪ {(T j).trace - r j}) ∪
       (⋃ i : ↥(S j), differences (P i * T j) (T j)) ∪
       differences (1 - T j) (∑ i ∈ S j, X j i * (1 - P i)))) ≠ ⊤

theorem intersections (K : Type) [Field K] [CharZero K] [Finite I] [Finite J]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (fit : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m)
    (D : I → I → ℕ) (S : J → Finset I) (r : J → ℕ) :
    joint n m a D S r ↔ ∃ p : I → Raw m a (cols K ι n),
      (∀ i j, finrank (E K ι n) ↥((p i).val ⊓ (p j).val) = D i j) ∧
      ∀ j, finrank (E K ι n) ↥((S j).inf fun i => (p i).val) = r j := by
  have s : Shape a n m := ⟨hn,rows,fit,area⟩
  have he : joint n m a D S r = Tables.Occurs ℚ n m a D S r := by
    unfold joint
    rw [mark_eq]
    rfl
  rw [cols_eq,he,Tables.rational_test K s]
  refine exists_congr fun p => and_congr ?_ Iff.rfl
  exact ⟨fun h i j => congrFun (congrFun h i) j,
    fun h => funext fun i => funext fun j => h i j⟩

#check intersections
#print axioms intersections

theorem square (K : Type) [Field K] [CharZero K] (a : ι → Fin k → ℕ)
    (rows : ∀ i, Antitone (a i)) (fit : ∀ i j, a i j ≤ k)
    (area : ∑ i, ∑ j, a i j = k * k) (positive : Nonempty (Raw k a (cols K ι (k+k)))) :
    (∃ P Q : Raw k a (cols K ι (k+k)), P.val ⊓ Q.val = ⊥) ↔
      ∀ i j, a i j + (j.val+1) ≤ k := by
  rw [cols_eq] at positive ⊢
  obtain ⟨P⟩ := positive
  have s : Shape a (k+k) k := ⟨rfl,rows,fit,area⟩
  simp only [← disjoint_iff]
  exact disjoint_iff_staircase (K := K) s ⟨P.val,P.property⟩

/-- Nine explicitly selected partitions, independent of the packing witness. -/
def sizes (i : Fin 9) (j : Fin 5) : ℕ :=
  if i.val = 3 then if j.val < 4 then 1 else 0
  else if i.val = 4 then if j.val < 3 then 1 else 0
  else if j.val ≠ 0 then 0 else if i.val < 3 then 4 else if i.val < 7 then 2 else 1

theorem obstruction (K : Type) [Field K] [CharZero K] :
    (∃ P Q : Raw 5 sizes (cols K (Fin 9) 10), P.val ⊓ Q.val = ⊥) ∧
    ¬ ∃ V : Submodule (E K (Fin 9) 10) (Fin 10 → E K (Fin 9) 10),
      finrank (E K (Fin 9) 10) V = 5 ∧
      ∀ P : Raw 5 sizes (cols K (Fin 9) 10),
        3 ≤ finrank (E K (Fin 9) 10) ↥(V ⊓ P.val) := by
  have he : sizes = Gr510.partitions := by
    have e : ∀ i j, sizes i j = Gr510.partitions i j := by decide
    exact funext fun i => funext (e i)
  rw [he, cols_eq]
  obtain ⟨P,Q,hd⟩ := Gr510.disjoint_pair K
  exact ⟨⟨P,Q,hd.eq_bot⟩,Gr510.no_cut K⟩

#check square
#print axioms square
#check obstruction
#print axioms obstruction

/-- Arbitrarily many independent inputs inside the partition (2,1).
The conclusion prescribes the field automorphism on all planes at once. -/
theorem two_large (K : Type) [Field K] [CharZero K] (a : ι → Fin k → ℕ)
    (hn : n = k + m) (rows : ∀ i, Antitone (a i)) (fit : ∀ i j, a i j ≤ m)
    (area : ∑ i, ∑ j, a i j = k * m) (positive : Nonempty (Raw m a (cols K ι n)))
    (D : Finset ι) (few : D.card ≤ 2) (small : ∀ i ∉ D, ∀ j, a i j ≤ 2 - j.val) :
    ∀ π : Equiv.Perm (Raw m a (cols K ι n)), ∃ σ : E K ι n ≃ₐ[F K ι n] E K ι n,
      ∀ P, moves σ P (π P) := by
  rw [cols_eq] at positive ⊢
  obtain ⟨P⟩ := positive
  have h : ∀ i ∉ D, staircase 2 (a i) := by
    intro i hi j hj
    have := small i hi j
    omega
  have s : Shape a n m := ⟨hn,rows,fit,area⟩
  intro π
  obtain ⟨σ,hσ⟩ :=
    (schubert_symmetric_staircase (K := K) s ⟨P.val,P.property⟩ D h (.inl few)).1 π
  exact ⟨σ,fun Q => (moves_eq σ Q (π Q)).mpr (DFunLike.congr_fun hσ Q)⟩

#check two_large
#print axioms two_large

end Referee
