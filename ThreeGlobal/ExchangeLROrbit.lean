module

public import ThreeGlobal.ExchangeLRSlack
public import ThreeGlobal.ExchangeLRSymmetry
public import ThreeGlobal.ExchangeLRInhabited
public import ThreeGlobal.ExchangeLRHit

/-!
# Orbital rank and the full-symmetry test without the total degree

The report requests only support and threshold information, including
for the initial positivity check. A binary transition can compute exact
LR coefficients internally. No multiplicities travel between transitions.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Orbit

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Exchange
open ThreePlane.Duality ThreePlane.Exchange.Wreath

variable {ι : Type} [Fintype ι] [Encodable ι] [DecidableEq ι] {d k n m : ℕ}
    {p : ι → Fin k → ℕ}

def values (s : Shape p n m) (e : Fin d ≃ ι) : Finset ℕ :=
  if inhabited s e then
    insert k ((Finset.Ico (k-m) (k-Certificate.skip (Fintype.card ι))).filter fun c => hit s e c)
  else ∅

theorem values_eq (s : Shape p n m) (e : Fin d ≃ ι) :
    values s e = Jacobian.values s := by
  rw [values]
  split
  next yes =>
    have pos := (inhabited_iff s e).mp yes
    have diag := (Jacobian.positive_iff ℚ s).mp pos
    ext c
    rw [Finset.mem_insert,Finset.mem_filter,Finset.mem_Ico,hit_iff s e pos,
      Jacobian.mem_values]
    constructor
    · rintro (rfl|⟨_,h⟩)
      · exact (Jacobian.mem_values s _).mp diag
      exact h
    intro h
    have b := centers_bounds s h
    apply or_iff_not_imp_left.mpr
    intro ne
    have := Certificate.gap s h ((Jacobian.mem_values s k).mp diag) (lt_of_le_of_ne b.2 ne)
    exact ⟨⟨b.1,by omega⟩,h⟩
  next no =>
    rw [inhabited_iff] at no
    exact (Finset.card_eq_zero.mp ((Jacobian.zero_iff ℚ s).mpr (by omega))).symm

def raw (k m : ℕ) (l : List (List ℕ)) (v : ValidInput k m l) : Finset ℕ :=
  if k = 2 then fromTwoStats k (rowWeights l)
  else if m = 2 then fromTwoStats k (colWeights l)
  else values ((validInput_iff ..).mp v).2 (Equiv.refl _)

theorem raw_eq (k m : ℕ) (l : List (List ℕ)) (v : ValidInput k m l) :
    raw k m l v = Jacobian.values ((validInput_iff ..).mp v).2 := by
  simp only [raw,fromTwoStats_eq]
  split
  next r => subst k; exact fromRows v
  split
  next r => subst m; exact fromColumns v
  exact values_eq ..

def report (k m : ℕ) (l : List (List ℕ)) : Except InputError (List ℕ) :=
  match h : validate k m l with
  | some err => .error err
  | none =>
    .ok ((raw k m l ((validate_iff_validInput ..).mp h)).sort (· ≤ ·))

theorem report_eq (k m : ℕ) (l : List (List ℕ)) :
    report k m l = Jacobian.report k m l := by
  rw [report,Jacobian.report]
  split <;> split <;> first | (rw [raw_eq]; done) | grind

variable (K : Type) [Field K] [CharZero K] {l : List (List ℕ)} {ts : List ℕ}

theorem report_iff (h : report k m l = .ok ts) (t : ℕ) :
    t ∈ ts ↔ ∃ P Q : ↥(solutions (geometricCell K (Fin l.length) (k+m)) (rows k l) m),
      (profile P Q).1 = t := by
  rw [report_eq] at h
  exact Jacobian.report_iff K h t

theorem report_valid (h : report k m l = .ok ts) :
    ValidInput k m l ∧
    ∃ s : Shape (rows k l) (k+m) m, ts.length = (Jacobian.values s).card := by
  rw [report_eq,Jacobian.report] at h
  split at h
  · contradiction
  next e =>
    cases h
    exact ⟨(validate_iff_validInput ..).mp e,((validate_eq_none_iff ..).mp e).2,
      Finset.length_sort ..⟩

theorem symmetric (h : report k m l = .ok ts) :
    (ts.length ≤ 2 ↔ Function.Surjective (geometricAction K (k+m) m (rows k l))) ∧
    (ts.length ≤ 2 ↔ Function.Surjective (incidenceAction K (k+m) m (rows k l))) := by
  obtain ⟨_,s,card⟩ := report_valid h
  rw [card]
  exact ⟨symmetric_iff K s,incidence_iff K s⟩

theorem bucket (h : report k m l = .ok ts) :
    Jacobian.bucket ts.length = Jacobian.bucket (genericDegree K (k+m) m (rows k l)) := by
  obtain ⟨_,s,card⟩ := report_valid h
  rw [card]
  exact Jacobian.bucket_eq K s

theorem rank (h : report k m l = .ok ts) :
    ∃ s : Shape (rows k l) (k+m) m,
      ts.length = Nat.card (Quotient (pairSetoid K s)) := by
  obtain ⟨_,s,card⟩ := report_valid h
  exact ⟨s,card.trans (Jacobian.orbit_card K s)⟩

theorem levels (h : report k m l = .ok ts) {d : ℕ} {xs : List (ℕ × ℕ)}
    (ans : algorithm k m l = .positive d xs) :
    ts.length = (xs.map Prod.snd).sum + 1 := by
  obtain ⟨_,s,card⟩ := report_valid h
  have g := ((algorithm_positive ℚ ..).mp ans).2.2.2.1
  exact card.trans ((Jacobian.values_card s).trans (g.central_count s))

end ThreePlane.Compute.LR.Orbit
