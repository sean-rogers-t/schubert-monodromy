module

public import ThreeGlobal.ExchangePermPrimitive

/-!
# One sheet over the Johnson graph

An elementary path argument suffices. Fix a vertex and count labels outside
its subset. At any vertex the neighbors of smaller count form a rectangle
connected by changing one coordinate. Adjacent vertices of equal count
have a common lower neighbor. Induction on the count now propagates the
existence of a strictly decreasing path to the fixed vertex.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters

open Equiv Finset Relation

variable {Ω Λ : Type*} {R : Ω → Ω → Prop} {A : Ω → Finset Λ} {r : ℕ}

/-- Two exchanges at a vertex removing the same letter or adding the same
letter have coincident or adjacent endpoints. In the geometric argument
this is the common-sum or common-intersection calculation. -/
def Shared (R : Ω → Ω → Prop) (A : Ω → Finset Λ) : Prop :=
  ∀ {P Q U : Ω}, R P Q → R P U →
    ∀ {u v w x : Λ}, u ∈ A P → v ∉ A P → w ∈ A P → x ∉ A P →
      Replace (A P) (A Q) u v → Replace (A P) (A U) w x →
      u = w ∨ v = x → Q = U ∨ R Q U

/-- Only local exchange and graph facts are required. -/
structure Rectangle (R : Ω → Ω → Prop) (A : Ω → Finset Λ) (r : ℕ) : Prop where
  symm : ∀ {P Q}, R P Q → R Q P
  size : ∀ P, (A P).card = r
  changes : ∀ P Q, R P Q → Adj (A P) (A Q)
  lifts : Lifts R A
  shared : Shared R A

section Descent

variable [DecidableEq Λ] {P X Y : Ω}

theorem Replace.lower_iff {s t b : Finset Λ} {u v : Λ}
    (h : Replace s t u v) (hu : u ∈ s) (hv : v ∉ s) :
    (t \ b).card < (s \ b).card ↔ u ∉ b ∧ v ∈ b := by
  rw [h.eq]
  by_cases vb : v ∈ b
  · rw [insert_sdiff_of_mem _ vb,erase_sdiff_comm]
    by_cases ub : u ∈ b
    · simp [ub]
    exact iff_of_true (card_erase_lt_of_mem (mem_sdiff.mpr ⟨hu,ub⟩)) ⟨ub,vb⟩
  rw [insert_sdiff_of_notMem _ vb, erase_sdiff_comm,
    card_insert_of_notMem (fun h => hv (mem_sdiff.mp (mem_of_mem_erase h)).1)]
  refine iff_of_false ?_ (fun he => vb he.2)
  by_cases h' : u ∈ s \ b
  · rw [card_erase_of_mem h']
    omega
  rw [erase_eq_of_notMem h']
  omega

/-- Count the excess letters relative to a chosen starting vertex. -/
def excess (A : Ω → Finset Λ) (P X : Ω) := (A X \ A P).card

theorem excess_self (A : Ω → Finset Λ) (P : Ω) : excess A P P = 0 := by
  simp [excess]

/-- All strictly lower neighbors are connected by at most two steps within
the lower levels. -/
theorem Rectangle.lower_neighbors (c : Rectangle R A r) {Z : Ω}
    (xy : R X Y) (xz : R X Z) (dy : excess A P Y < excess A P X)
    (dz : excess A P Z < excess A P X) :
    ∃ W, excess A P W < excess A P X ∧ (Y = W ∨ R Y W) ∧ (Z = W ∨ R Z W) := by
  obtain ⟨u,hu,v,hv,m⟩ := c.changes _ _ xy
  obtain ⟨w,hw,x,hx,n⟩ := c.changes _ _ xz
  obtain ⟨W,e,p⟩ := c.lifts X u hu x hx
  have ub := ((m.lower_iff (b := A P) hu hv).mp dy).1
  have xb := ((n.lower_iff (b := A P) hw hx).mp dz).2
  exact ⟨W,(p.lower_iff hu hx).mpr ⟨ub,xb⟩,
    c.shared xy e hu hv hu hx m p (.inl rfl),c.shared xz e hw hx hu hx n p (.inr rfl)⟩

/-- An edge of constant excess lies in a triangle descending toward P. -/
theorem Rectangle.level_triangle (c : Rectangle R A r) (xy : R X Y)
    (eq : excess A P X = excess A P Y) :
    ∃ W, excess A P W < excess A P X ∧ R X W ∧ R Y W := by
  obtain ⟨u,hu,v,hv,m⟩ := c.changes _ _ xy
  have uv : u ≠ v := fun e => hv (e ▸ hu)
  have vy := (m v).mpr (.inl rfl)
  have uy : u ∉ A Y := fun hy => ((m u).mp hy).elim uv (fun h => h.1 rfl)
  have inside (up : u ∈ A P) : v ∈ A P := by
    by_contra nv
    have smaller : excess A P X < excess A P Y :=
      ((m.reverse hu hv).lower_iff vy uy).mpr ⟨nv,up⟩
    exact smaller.ne eq
  have miss : A X ≠ A P := fun he => hv (he.symm ▸ inside (he ▸ hu))
  obtain ⟨a,ha,ap⟩ := not_subset.mp
    (fun h => miss (eq_of_subset_of_card_le h (by rw [c.size,c.size])))
  obtain ⟨b,hb,bx⟩ := not_subset.mp
    (fun h => miss (eq_of_subset_of_card_le h (by rw [c.size,c.size])).symm)
  suffices ∃ W, excess A P W < excess A P X ∧ R X W ∧ (Y = W ∨ R Y W) by
    obtain ⟨W,lt,e,h⟩ := this
    exact ⟨W,lt,e,h.resolve_left (fun he => lt.ne (he ▸ eq.symm))⟩
  by_cases up : u ∈ A P
  · obtain ⟨W,e,n⟩ := c.lifts X a ha v hv
    exact ⟨W,(n.lower_iff ha hv).mpr ⟨ap,inside up⟩,e,
      c.shared xy e hu hv ha hv m n (.inr rfl)⟩
  obtain ⟨W,e,n⟩ := c.lifts X u hu b bx
  exact ⟨W,(n.lower_iff hu bx).mpr ⟨up,hb⟩,e,c.shared xy e hu hv hu bx m n (.inl rfl)⟩

/-- A decreasing path ends at the particular vertex P, not merely at its
set of labels. -/
def Descends (R : Ω → Ω → Prop) (A : Ω → Finset Λ) (P X : Ω) : Prop :=
  ReflTransGen (fun U V => R U V ∧ excess A P V < excess A P U) X P

theorem Rectangle.descends_edge (c : Rectangle R A r) (n : ℕ) (xy : R X Y)
    (dx : excess A P X ≤ n) (dy : excess A P Y ≤ n) :
    Descends R A P X ↔ Descends R A P Y := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨W,lt,_⟩ := c.level_triangle xy (show excess A P X = excess A P Y by omega)
    omega
  | succ n ih =>
    have down {U V} (e : R U V) (lt : excess A P V < excess A P U)
        (le : excess A P U ≤ n+1) : Descends R A P U ↔ Descends R A P V := by
      refine ⟨fun q => ?_,fun q => ReflTransGen.head ⟨e,lt⟩ q⟩
      rcases ReflTransGen.cases_head q with rfl | ⟨Z,⟨ez,dz⟩,qz⟩
      · rw [excess_self] at lt
        omega
      obtain ⟨W,dw,vw,zw⟩ := c.lower_neighbors e ez lt dz
      have via {T} (ht : excess A P T < excess A P U) (tw : T = W ∨ R T W) :
          Descends R A P T ↔ Descends R A P W := by
        rcases tw with rfl | edge
        · exact Iff.rfl
        exact ih edge (by omega) (by omega)
      exact (via lt vw).mpr ((via dz zw).mp qz)
    rcases lt_trichotomy (excess A P X) (excess A P Y) with lt | eq | gt
    · exact (down (c.symm xy) lt dy).symm
    · obtain ⟨W,lt,xw,yw⟩ := c.level_triangle xy eq
      exact (down xw lt dx).trans (down yw (eq ▸ lt) dy).symm
    exact down xy gt dx

end Descent

/-- A connected component contains at most one vertex with any given
subset of labels. In particular this rules out nonsingleton covering fibers. -/
theorem Rectangle.eq_of_path (c : Rectangle R A r) {P Q : Ω}
    (walk : ReflTransGen R P Q) (eq : A P = A Q) : P = Q := by
  classical
  have down : Descends R A P Q := by
    clear eq
    induction walk with
    | refl => exact .refl
    | tail _ e ih =>
      exact (c.descends_edge (_ + _) e (Nat.le_add_right _ _) (Nat.le_add_left _ _)).mp ih
  rcases ReflTransGen.cases_head down with eq | ⟨Z,⟨_,dz⟩,_⟩
  · exact eq.symm
  have zero : excess A P Q = 0 := by simp [excess,eq]
  exact (Nat.not_lt_zero _ (zero ▸ dz)).elim

theorem Rectangle.injective (c : Rectangle R A r)
    (connected : ∀ P Q, ReflTransGen R P Q) : Function.Injective A :=
  fun {P Q} => c.eq_of_path (connected P Q)

variable {G : Type*} [Group G] {π : G →* Perm Ω} {ρ : G →* Perm Λ}

/-- The same permutation conclusion on a connected component with all the
local exchange properties. The middle level is allowed here. -/
theorem Labels.classify_connected [Nonempty Ω] [Fintype Λ] (l : Labels π ρ R A r)
    (symm : ∀ {P Q}, R P Q → R Q P) (shared : Shared R A)
    (connected : ∀ P Q, ReflTransGen R P Q) (hr : 2 ≤ r) (hs : r + 2 ≤ Fintype.card Λ) :
    FullSubsetAction π ρ R (min r (Fintype.card Λ - r)) := by
  classical
  have c : Rectangle R A r := ⟨symm,l.size,l.changes,l.lifts,shared⟩
  have inj := c.injective connected
  by_cases h : r ≤ Fintype.card Λ - r
  · rw [min_eq_left h]
    exact l.classify_of_injective inj hr (by omega)
  rw [min_eq_right (by omega)]
  apply l.compl.classify_of_injective _ (by omega) (by omega)
  intro U V e
  apply inj
  simpa using congrArg (fun s : Finset Λ => sᶜ) e

end ThreePlane.Exchange.Letters
