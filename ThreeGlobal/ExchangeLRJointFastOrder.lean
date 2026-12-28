module

public import ThreeGlobal.ExchangeLRJointFastScan

/-! A finite center and arm traversal for the full star. -/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open ThreePlane.Pair ThreePlane.Profile

variable {ι : Type} {n : ℕ}

def initial (c : ℤ) : VectorZ ι n
  | none => c
  | some _ => -1

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

def order (ι : Type) [Fintype ι] [Encodable ι] [DecidableEq ι] (n : ℕ) : List (ArmArrow ι n) :=
  (Projection.enum ι).flatMap fun i =>
    (i,none) :: (List.finRange n).reverse.map fun j => (i,some j)

theorem mem_order (b : ArmArrow ι n) : b ∈ order ι n := by
  rcases b with ⟨i,_|j⟩
  · exact List.mem_flatMap.mpr ⟨i,Projection.mem_enum _,List.mem_cons_self⟩
  exact List.mem_flatMap.mpr ⟨i,Projection.mem_enum _,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨j,List.mem_reverse.mpr (List.mem_finRange _),rfl⟩)⟩

private theorem complete (c : ℤ) (hc : 0 ≤ c) (v : ArmVertex ι n) (hv : initial c v < 0) :
    ∃ b ∈ order ι n, armSource b = v := by
  rcases v with _|⟨i,j⟩
  · exact False.elim ((not_lt_of_ge hc) hv)
  cases j using Fin.lastCases with
  | last => exact ⟨(i,none),mem_order _,rfl⟩
  | cast j => exact ⟨(i,some j),mem_order _,rfl⟩

def search (high : Bool) (center : Band) (bounds : Limits ι n)
    (accept : VectorZ ι n → Bool) : VectorZ ι n :=
  (trial high center fun c =>
    if 0 ≤ c then scan high bounds accept (order ι n) (initial c) else none).getD 0

theorem search_eq {high : Bool} {center : Band} {bounds : Limits ι n}
    {accept : VectorZ ι n → Bool} {x : VectorZ ι n}
    (nonneg : 0 ≤ x) (ok : accept x = true)
    (cen : center.1 ≤ x none ∧ x none ≤ center.2)
    (avail : ∀ b y, Agrees y x →
      (bounds b y).1 ≤ x (armSource b) ∧ x (armSource b) ≤ (bounds b y).2)
    (primary : ∀ y, accept y = true → sign high (y none) ≤ sign high (x none))
    (optimal : ∀ y, accept y = true → y none = x none →
      ∀ v, sign high (y v) ≤ sign high (x v)) :
    search high center bounds accept = x := by
  have hc : 0 ≤ x none := nonneg _
  unfold search
  suffices h : trial high center (fun c =>
      if 0 ≤ c then scan high bounds accept (order ι n) (initial c) else none) = some x by
    rw [h,Option.getD_some]
  refine trial_best cen ?_ ?_
  · rw [ite_eq_left hc]
    refine scan_best nonneg ok avail optimal ?_ hc (complete _ hc)
    rintro (_|a)
    · exact fun _ => rfl
    intro he
    exact False.elim ((by decide : ¬ (0 : ℤ) ≤ -1) he)
  intro c y hy
  split at hy
  next h =>
    obtain ⟨a,e⟩ := scan_hit hy
    have he : c = y none := e none h
    rw [he]
    exact primary y a
  contradiction

end ThreePlane.Exchange.Algorithm.Joint.Fast
