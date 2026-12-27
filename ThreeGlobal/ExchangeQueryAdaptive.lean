module

public import ThreeGlobal.ExchangeQuerySelection

/-!
# Adaptive testing

A decision tree may branch on arbitrary answers and make repeated
queries. On a reference input that must be distinguished from every
other code, its path has to read all bits. A tree that determines the
whole code must do so on every input. Repeating a test cannot help.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

variable {D B T A : Type} {code : D → B → Bool} {value : T → D → A}
    {d₀ : D} {good : T → Prop} {t : T} {b c : B}

inductive QueryTree (T A R : Type)
  | done (result : R)
  | ask (test : T) (next : A → QueryTree T A R)

namespace QueryTree

variable {R S : Type}

def run (q : QueryTree T A R) (answer : T → A) : R :=
  match q with
  | .done r => r
  | .ask t next => (next (answer t)).run answer

def path (q : QueryTree T A R) (answer : T → A) : List T :=
  match q with
  | .done _ => []
  | .ask t next => t :: (next (answer t)).path answer

theorem consistent (q : QueryTree T A R) (f g : T → A)
    (agree : ∀ t ∈ q.path g, f t = g t) : q.run f = q.run g := by
  induction q with
  | done _ => rfl
  | ask t next ih =>
    rw [run,run,agree t (by simp [path])]
    exact ih _ (fun u hu => agree u (by simpa only [path,List.mem_cons] using Or.inr hu))

theorem reads_all (q : QueryTree T A R) (onto : Function.Surjective code)
    (single : OneBit code value)
    (recognize : ∀ d, q.run (fun t => value t d) = q.run (fun t => value t d₀) →
      code d = code d₀) (b : B) :
    ∃ t ∈ q.path (fun t => value t d₀), ReadsBit code value t b := by
  refine single.witness onto (d₀ := d₀) (good := fun t =>
    t ∈ q.path (fun u => value u d₀)) ?_ b
  exact fun d eq => recognize d (q.consistent _ _ eq)

theorem distinct_lower_bound [DecidableEq T] (q : QueryTree T A R)
    (onto : Function.Surjective code) (single : OneBit code value)
    (recognize : ∀ d, q.run (fun t => value t d) = q.run (fun t => value t d₀) →
      code d = code d₀) :
    Nat.card B ≤ (q.path (fun t => value t d₀)).toFinset.card := by
  apply test_lower_bound (d₀ := d₀) onto single
  intro d same
  exact recognize d (q.consistent _ _ (fun t ht => same t (List.mem_toFinset.mpr ht)))

theorem lower_bound (q : QueryTree T A R)
    (onto : Function.Surjective code) (single : OneBit code value)
    (recognize : ∀ d, q.run (fun t => value t d) = q.run (fun t => value t d₀) →
      code d = code d₀) :
    Nat.card B ≤ (q.path (fun t => value t d₀)).length := by
  classical
  exact (q.distinct_lower_bound onto single recognize).trans (List.toFinset_card_le _)

theorem lower_everywhere (q : QueryTree T A R)
    (onto : Function.Surjective code) (single : OneBit code value)
    (decode : ∀ d e, q.run (fun t => value t d) = q.run (fun t => value t e) → code d = code e)
    (d : D) :
    Nat.card B ≤ (q.path (fun t => value t d)).length :=
  q.lower_bound onto single (fun e => decode e d)

end QueryTree
end ThreePlane.Exchange.Wreath
