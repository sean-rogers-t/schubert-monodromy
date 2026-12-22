module

public import Schubert.PenRamification
public import Schubert.SpecialDirect

@[expose] public section

/-! # The exceptional set, exact solution counts and cycle degree -/

noncomputable section
namespace Schubert.OneInput
open Topology Filter PenFlag PenMember FrameMap Analytic PenSolutions Intrinsic Global
open Divisorial MvPolynomial

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

def allSolutions (P : Flag ℂ α β a i) (b : Base P) :
    (projection P ⁻¹' {b}) ≃ Solutions (Fintype.card α) (underlying b.val) where
  toFun u := ⟨u.val.val.2.toSubmodule,solution_dim _,by
    intro j
    exact (congrArg (fun C : Base P => Meets u.val.val.2.toSubmodule
      (C.val j).toSubmodule) (show u.val.val.1 = b from u.property)).mp (u.val.property j)⟩
  invFun H := ⟨⟨(b,GrassField.ofSubmodule H.val _ (by
    rw [H.property.1,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi])),H.property.2⟩,rfl⟩
  left_inv u := Subtype.ext (Subtype.ext (Prod.ext u.property.symm rfl))
  right_inv _ := rfl

/-- A single ramification of index two, all other sheets ordinary,
and the special fiber including its nilpotents. -/
def SimpleBranchAt [Fintype ι] (P : Flag ℂ α β a i) (d : ℕ) (b : Base P) : Prop :=
  2 ≤ d ∧ SimpleInput ℂ (a:=a) b.val ∧
  Nat.card (Solutions (Fintype.card α) (underlying b.val)) + 1 = d ∧
  OneDouble (projection P) b ∧
  ∀ z, projection P z = b →
    (¬ IsLocalHomeomorphOn (projection P) {z} ↔
      ¬ Regular z.val.2.toSubmodule (underlying b.val))

variable [Fintype ι] (i : ι) [DecidablePred (slots α β a i)]
    (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) {d : ℕ}

theorem simple_at (b : ℂ) (hs : SimpleAt i x v h d b) :
    SimpleBranchAt (flagOf i x v h) d (param i x v h b) := by
  obtain ⟨simple,num,H,ns,other,germ⟩ := hs
  obtain ⟨z,over,eq,ram,ord⟩ := ramification i x v h b germ
  refine ⟨germ.1,simple,num,⟨z,over,ram,ord⟩,fun y hy => ?_⟩
  by_cases same : y = z
  · subst y
    rw [eq]
    exact iff_of_true ram.ramified ns
  have neq : allSolutions _ (param i x v h b) ⟨y,hy⟩ ≠ H := by
    intro bad
    apply same
    apply Subtype.ext
    refine Prod.ext (hy.trans over.symm) ?_
    rw [eq]
    exact Module.Grassmannian.ext (congrArg Subtype.val bad)
  exact iff_of_false (not_not.mpr (ord _ hy same)) (not_not.mpr (other _ neq))

theorem all_members (control : BranchControl i x v h d) (b : Base (flagOf i x v h))
    (hb : b ∈ branchValues (flagOf i x v h)) :
    ∃ t : ℂ, param i x v h t = b ∧ SimpleAt i x v h d t := by
  obtain ⟨t,ht⟩ := ((member_bij i x v h).2 _).mp b.property
  have nt : ¬ Transverse (a:=a) (member i x v h t) := by rw [ht]; exact hb
  cases t with
  | none => exact (nt control.1).elim
  | some t => exact ⟨t,Subtype.ext ht,(control.2 t).2 nt⟩

theorem exceptional (control : BranchControl i x v h d)
    (bad : let S := {t : ℂ | ¬ Transverse (a:=a) (member i x v h (some t))}
      S.Finite ∧ (1 < d → S.Nonempty)) :
    let P := flagOf i x v h
    (branchValues P).Finite ∧ ((branchValues P).Nonempty ↔ 1 < d) ∧
    ∀ b ∈ branchValues P, SimpleBranchAt P d b := by
  let P := flagOf i x v h
  have all (b : Base P) (hb : b ∈ branchValues P) : SimpleBranchAt P d b := by
    obtain ⟨t,rfl,hs⟩ := all_members i x v h control b hb
    exact simple_at i x v h t hs
  refine ⟨(bad.1.image (param i x v h)).subset ?_,⟨?_,?_⟩,all⟩
  · intro b hb
    obtain ⟨t,rfl,_⟩ := all_members i x v h control b hb
    exact ⟨t,hb,rfl⟩
  · rintro ⟨b,hb⟩
    exact (all b hb).1
  intro hd
  obtain ⟨t,ht⟩ := bad.2 hd
  exact ⟨param i x v h t,ht⟩

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total in
theorem all_degrees (control : BranchControl i x v h (sheetCount ℂ α β a hk))
    (b : Base (flagOf i x v h)) :
    Special.DegreeAt (a:=a) b.val (sheetCount ℂ α β a hk) := by
  by_cases ht : Transverse (a:=a) b.val
  · rw [Special.count hk hm cap total ℂ]
    exact Special.transverse_degree hk hm cap total ⟨_,ht⟩
  obtain ⟨t,rfl,simple,num,_⟩ := all_members i x v h control b ht
  have mem := (control.2 t).1
  let B := member i x v h (some t)
  exact ⟨Intersection.closed B (Nat.add_pos_left hk _) mem,
    Intersection.finite_of_open B mem,(Intersection.simple_degree B hk mem simple).trans num⟩

end Schubert.OneInput
