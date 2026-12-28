module

public import ThreeGlobal.ExchangeLRJoint

/-!
# Early exit on bounded coordinate intervals

Read the center first. On every arm read the terminal source, then its
predecessors in decreasing order. A negative entry marks an unvisited
vertex. The search visits a single branch at a time and returns at the
first accepted vector.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open ThreePlane.Pair ThreePlane.Profile

abbrev Band := ℤ × ℤ

def sign (high : Bool) (x : ℤ) : ℤ := if high then x else -x

@[simp] theorem sign_sign (high : Bool) (x : ℤ) : sign high (sign high x) = x := by
  cases high <;> simp [sign]

variable {A : Type}

/-- Test consecutive integers downwards, using the supplied continuation. -/
def seek (k : ℤ → Option A) (top : ℤ) : ℕ → Option A
  | 0 => none
  | n+1 => match k top with
    | some a => some a
    | none => seek k (top - 1) n

private theorem seek_hit {k : ℤ → Option A} {a : A} {top : ℤ} {len : ℕ}
    (h : seek k top len = some a) : ∃ x, k x = some a := by
  induction len generalizing top with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at h
    split at h
    next b e => exact ⟨top,e.trans h⟩
    next => exact ih h

private theorem seek_best {k : ℤ → Option A} {a : A} {top x : ℤ} {len : ℕ}
    (lo : top - len < x) (hi : x ≤ top)
    (hx : k x = some a) (optimal : ∀ y b, k y = some b → y ≤ x) :
    seek k top len = some a := by
  induction len generalizing top with
  | zero => omega
  | succ n ih =>
    rw [seek]
    by_cases h : top = x
    · rw [h,hx]
    have he : k top = none := by
      cases hp : k top with
      | none => rfl
      | some b => exact False.elim (h (le_antisymm (optimal top b hp) hi))
    rw [he]
    exact ih (by omega) (by omega)

def trial (high : Bool) (bounds : Band) (k : ℤ → Option A) : Option A :=
  let top := if high then bounds.2 else -bounds.1
  seek (fun z => k (sign high z)) top (bounds.2 - bounds.1 + 1).toNat

theorem trial_hit {high : Bool} {b : Band} {k : ℤ → Option A} {a : A}
    (h : trial high b k = some a) : ∃ x, k x = some a := by
  unfold trial at h
  obtain ⟨x,hx⟩ := seek_hit h
  exact ⟨sign high x,hx⟩

theorem trial_best {high : Bool} {b : Band} {k : ℤ → Option A} {a : A} {x : ℤ}
    (bounds : b.1 ≤ x ∧ x ≤ b.2)
    (hx : k x = some a) (optimal : ∀ y z, k y = some z → sign high y ≤ sign high x) :
    trial high b k = some a := by
  apply seek_best (x := sign high x)
  · cases high <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> omega
  · cases high <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> omega
  · rw [sign_sign,hx]
  intro y z h
  simpa only [sign_sign] using optimal (sign high y) z h

variable {ι : Type} {n : ℕ} [DecidableEq ι]

abbrev Limits (ι : Type) (n : ℕ) := ArmArrow ι n → VectorZ ι n → Band

/-- Assigned coordinates are never overwritten. -/
def scan (high : Bool) (bounds : Limits ι n) (accept : VectorZ ι n → Bool)
    (todo : List (ArmArrow ι n)) (p : VectorZ ι n) : Option (VectorZ ι n) :=
  match todo with
  | [] => if accept p then some p else none
  | b :: bs =>
    if 0 ≤ p (armSource b) then scan high bounds accept bs p
    else trial high (bounds b p) fun z =>
      if 0 ≤ z then scan high bounds accept bs (Function.update p (armSource b) z) else none

def Agrees (p x : VectorZ ι n) : Prop := ∀ v, 0 ≤ p v → p v = x v

variable {high : Bool} {bounds : Limits ι n} {accept : VectorZ ι n → Bool}
    {todo : List (ArmArrow ι n)} {p x : VectorZ ι n}

private theorem agrees_update (h : Agrees p x) (v : ArmVertex ι n) :
    Agrees (Function.update p v (x v)) x := by
  intro w hw
  by_cases e : w = v
  · rw [e,Function.update_self]
  rw [Function.update_of_ne e] at hw ⊢
  exact h w hw

theorem scan_hit (h : scan high bounds accept todo p = some x) :
    accept x = true ∧ Agrees p x := by
  induction todo generalizing p with
  | nil =>
    rw [scan] at h
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      exact ⟨e,fun _ _ => rfl⟩
    contradiction
  | cons b bs ih =>
    rw [scan] at h
    split at h
    · exact ih h
    next hn =>
      obtain ⟨z,hz⟩ := trial_hit h
      split at hz
      · obtain ⟨a,e⟩ := ih hz
        refine ⟨a,fun v hv => ?_⟩
        have ne : v ≠ armSource b := fun eq => hn (eq ▸ hv)
        simpa only [Function.update_of_ne ne] using e v (by rwa [Function.update_of_ne ne])
      contradiction

/-- Pointwise extremality after fixing the center makes the depth-first
search stop at the desired packet, regardless of the arm order. -/
theorem scan_best (nonneg : 0 ≤ x) (ok : accept x = true)
    (avail : ∀ b y, Agrees y x →
      (bounds b y).1 ≤ x (armSource b) ∧ x (armSource b) ≤ (bounds b y).2)
    (optimal : ∀ y, accept y = true → y none = x none →
      ∀ v, sign high (y v) ≤ sign high (x v))
    (matchX : Agrees p x) (center : 0 ≤ p none)
    (complete : ∀ v, p v < 0 → ∃ b ∈ todo, armSource b = v) :
    scan high bounds accept todo p = some x := by
  induction todo generalizing p with
  | nil =>
    have e : p = x := funext fun v => matchX v (le_of_not_gt fun h => by
      obtain ⟨b,hb,_⟩ := complete v h
      contradiction)
    rw [scan,e,ite_eq_left ok]
  | cons b bs ih =>
    rw [scan]
    split
    next assigned =>
      refine ih matchX center ?_
      intro v hv
      obtain ⟨a,ha,rfl⟩ := complete v hv
      rcases List.mem_cons.mp ha with rfl|ha
      · exact False.elim ((not_lt_of_ge assigned) hv)
      exact ⟨_,ha,rfl⟩
    next fresh =>
      have nc : (none : ArmVertex ι n) ≠ armSource b := fun h => fresh (h ▸ center)
      refine trial_best (avail b p matchX) ?_ ?_
      · rw [ite_eq_left (show 0 ≤ x (armSource b) from nonneg _)]
        refine ih (agrees_update matchX _) (by rwa [Function.update_of_ne nc]) ?_
        intro v hv
        have ne : v ≠ armSource b := by
          rintro rfl
          rw [Function.update_self] at hv
          exact (not_lt_of_ge (nonneg _)) hv
        rw [Function.update_of_ne ne] at hv
        obtain ⟨a,ha,rfl⟩ := complete v hv
        exact ⟨_,(List.mem_cons.mp ha).resolve_left fun e => ne (congrArg armSource e),rfl⟩
      intro z y hy
      split at hy
      next hz =>
        obtain ⟨acc,ag⟩ := scan_hit hy
        have e : y none = x none := by
          rw [← ag none (by rwa [Function.update_of_ne nc]),Function.update_of_ne nc]
          exact matchX _ center
        have ez : z = y (armSource b) := by
          simpa only [Function.update_self] using
            ag (armSource b) (by rwa [Function.update_self])
        rw [ez]
        exact optimal y acc e _
      contradiction

end ThreePlane.Exchange.Algorithm.Joint.Fast
