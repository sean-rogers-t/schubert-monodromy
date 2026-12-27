module

public import ThreeGlobal.ExchangeWreathMatrix

/-!
# Recognizing the synchronized classes

The vertices have coordinates in I × Λ. For each pair of indices the
matrix M records all distances between their two fibers. A supported
generator moves the second fiber precisely when that matrix varies by row.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G I Ω Λ D : Type} [Group G] {π : G →* Perm Ω}
  {e : Ω ≃ I × Λ} {M : I → I → Λ → Λ → D}

/-- The natural action on letters. -/
abbrev natural (Λ : Type) := MonoidHom.id (Perm Λ)

/-- A vertical element fixes every index. -/
def Vertical (π : G →* Perm Ω) (e : Ω ≃ I × Λ) (g : G) (σ : I → Perm Λ) : Prop :=
  ∀ i, At π (natural Λ) e g i i (σ i)

/-- Transport of the distance matrices in coordinates. -/
def Preserves (M : I → I → Λ → Λ → D) (δ : Perm I) (σ : I → Perm Λ) : Prop :=
  ∀ i j a b, M (δ i) (δ j) (σ i a) (σ j b) = M i j a b

theorem Preserves.varies {δ : Perm I} {σ : I → Perm Λ} (h : Preserves M δ σ) (i j : I) :
    Varies (M (δ i) (δ j)) ↔ Varies (M i j) := by
  constructor <;> rintro ⟨a,b,u,ne⟩
  · obtain ⟨a,rfl⟩ := (σ i).surjective a
    obtain ⟨b,rfl⟩ := (σ i).surjective b
    obtain ⟨u,rfl⟩ := (σ j).surjective u
    exact ⟨a,b,u,by rwa [h,h] at ne⟩
  exact ⟨σ i a,σ i b,σ j u,by rwa [h,h]⟩

variable [Fintype Λ] [LinearOrder D]

/-- For two-letter fibers the simultaneous choice of signs identifies the
shorter diagonal in every pair of moved fibers. -/
def Coherent (M : I → I → Λ → Λ → D) (σ : I → Perm Λ) : Prop :=
  Fintype.card Λ = 2 → ∃ a : I → Λ, ∀ i j, σ i ≠ 1 → σ j ≠ 1 →
    σ i (a i) ≠ a i ∧ M i j (a i) (a j) < M i j (σ i (a i)) (a j)

theorem Preserves.chosen {δ : Perm I} {σ : I → Perm Λ} (h : Preserves M δ σ)
    {i j : I} {a b : Λ} (key : Chosen (M i j) a b) :
    Chosen (M (δ i) (δ j)) (σ i a) (σ j b) := by
  intro x hx
  obtain ⟨x,rfl⟩ := (σ i).surjective x
  rw [h,h]
  exact key x (fun eq => hx (congrArg (σ i) eq))

variable [DecidableEq Λ]

/-- Local information about an element swapping a and b in fiber i.
Every other restriction is trivial or a transposition. The bisector test
and the two-letter signs are explicit hypotheses. -/
structure Pattern (M : I → I → Λ → Λ → D) (i : I) (a b : Λ) (σ : I → Perm Λ) : Prop where
  here : σ i = swap a b
  simple : ∀ j, σ j = 1 ∨ ∃ x y, σ j = swap x y
  fixed : ∀ j u, σ j u = u ↔ M i j a u = M i j b u
  signs : Coherent M σ

/-- The group-theoretic inputs to the matching argument. The distance
test itself requires a separate geometric proof. -/
structure Swaps (π : G →* Perm Ω) (e : Ω ≃ I × Λ) (M : I → I → Λ → Λ → D) : Prop where
  invariant : ∀ g δ σ, (∀ i, At π (natural Λ) e g i (δ i) (σ i)) → Preserves M δ σ
  realize : ∀ i a b, a ≠ b → ∃ g σ, Vertical π e g σ ∧ Pattern M i a b σ

variable {i j : I} {a b : Λ} {σ : I → Perm Λ} {g : G}

theorem Pattern.active (h : Pattern M i a b σ) (ab : a ≠ b) : σ i ≠ 1 := by
  intro eq
  have he := DFunLike.congr_fun (h.here.symm.trans eq) a
  exact ab (by simpa using he.symm)

theorem Pattern.varies_of_active (h : Pattern M i a b σ) (hj : σ j ≠ 1) :
    Varies (M i j) := by
  by_contra bad
  exact hj (Perm.ext fun u => (h.fixed j u).mpr (by
    by_contra ne
    exact bad ⟨a,b,u,ne⟩))

theorem Swaps.vertical (s : Swaps π e M) (hg : Vertical π e g σ) : Preserves M 1 σ :=
  s.invariant g 1 σ hg

theorem Swaps.rows (s : Swaps π e M) (i j : I) : Rows (M i j) := by
  intro a b ab
  obtain ⟨g,σ,hg,h⟩ := s.realize i a b ab
  have u := s.vertical hg i j
  rw [h.here] at u
  exact ⟨σ j,h.simple j,u⟩

/-- The unique matching extracted from the matrix is onto, since any
transposition at the target can be lifted with both indices fixed. -/
theorem Swaps.match_exists (s : Swaps π e M) (h : Varies (M i j)) :
    ∃ m : Perm Λ, ∀ x, Chosen (M i j) x (m x) := by
  classical
  choose f hf using (fun x => ((s.rows i j).matching h x).exists)
  have surj : Function.Surjective f := by
    intro y
    by_cases eq : f y = y
    · exact ⟨y,eq⟩
    obtain ⟨g,σ,hg,p⟩ := s.realize j (f y) y eq
    have k : Chosen (M i j) (σ i y) (σ j (f y)) := (s.vertical hg).chosen (hf y)
    rw [p.here,swap_apply_left] at k
    exact ⟨σ i y,(s.rows i j).unique_chosen h (hf _) k⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,hf⟩

def Swaps.matching (s : Swaps π e M) (h : Varies (M i j)) : Perm Λ :=
  (s.match_exists h).choose

theorem Swaps.matched (s : Swaps π e M) (h : Varies (M i j)) (x : Λ) :
    Chosen (M i j) x (s.matching h x) := (s.match_exists h).choose_spec x

theorem Swaps.match_transport (s : Swaps π e M) (h : Varies (M i j))
    {δ : Perm I} (d : Preserves M δ σ) (x : Λ) :
    s.matching ((d.varies i j).mpr h) (σ i x) = σ j (s.matching h x) :=
  (s.rows _ _).unique_chosen ((d.varies i j).mpr h) (s.matched _ _) (d.chosen (s.matched h x))

theorem Swaps.match_vertical (s : Swaps π e M) (h : Varies (M i j))
    (hg : Vertical π e g σ) (x : Λ) :
    s.matching h (σ i x) = σ j (s.matching h x) :=
  s.match_transport h (s.vertical hg) x

theorem Swaps.active (s : Swaps π e M) (h : Varies (M i j))
    (hg : Vertical π e g σ) : σ i ≠ 1 ↔ σ j ≠ 1 := by
  apply not_congr
  constructor
  · intro eq
    apply Perm.ext
    intro x
    obtain ⟨y,rfl⟩ := (s.matching h).surjective x
    rw [← s.match_vertical h hg,eq,Perm.one_apply,Perm.one_apply]
  intro eq
  exact Perm.ext fun x => (s.matching h).injective (by rw [s.match_vertical h hg,eq]; rfl)

theorem Swaps.pattern_iff (s : Swaps π e M) (hg : Vertical π e g σ)
    (p : Pattern M i a b σ) (ne : a ≠ b) (j : I) :
    Varies (M i j) ↔ σ j ≠ 1 :=
  ⟨fun h => (s.active h hg).mp (p.active ne),p.varies_of_active⟩

variable [Nontrivial Λ]

theorem Swaps.equivalence (s : Swaps π e M) : Equivalence (fun i j => Varies (M i j)) := by
  obtain ⟨a,b,ab⟩ := exists_pair_ne Λ
  have test (i : I) : ∃ g σ, Vertical π e g σ ∧ σ i ≠ 1 ∧
      ∀ j, Varies (M i j) ↔ σ j ≠ 1 := by
    obtain ⟨g,σ,hg,p⟩ := s.realize i a b ab
    exact ⟨g,σ,hg,p.active ab,s.pattern_iff hg p ab⟩
  constructor
  · intro i
    obtain ⟨_,_,_,hi,h⟩ := test i
    exact (h i).mpr hi
  · intro i j ij
    obtain ⟨_,_,hg,hj,h⟩ := test j
    exact (h i).mpr ((s.active ij hg).mpr hj)
  intro i j k ij jk
  obtain ⟨_,_,hg,hi,h⟩ := test i
  exact (h k).mpr ((s.active jk hg).mp ((s.active ij hg).mp hi))

/-- The synchronization classes are determined by the distance matrices. -/
def Swaps.classes (s : Swaps π e M) : Setoid I where
  r i j := Varies (M i j)
  iseqv := s.equivalence

end ThreePlane.Exchange.Wreath
