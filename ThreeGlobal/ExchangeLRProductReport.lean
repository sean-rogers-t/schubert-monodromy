module

public import ThreeGlobal.ExchangeLRProductLevels

/-!
# Detecting uniqueness without listing all towers

A branch returns either no possibility, the unique possibility, or
at least two possibilities. In the last case the whole search can
stop immediately. The proof concerns exact uniqueness, even when the
same possibility is generated more than once.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

inductive Report where
  | zero
  | one (xs : Levels)
  | many
  deriving DecidableEq, Repr

namespace Report

def Models (a : Report) (P : Levels → Prop) : Prop :=
  match a with
  | .zero => ∀ x, ¬ P x
  | .one u => ∀ x, P x ↔ x = u
  | .many => ∃ x y, P x ∧ P y ∧ x ≠ y

variable {a b : Report} {P Q : Levels → Prop}

theorem Models.congr (h : Models a P) (e : ∀ x, P x ↔ Q x) : Models a Q :=
  (funext (fun x => propext (e x))) ▸ h

theorem Models.one_iff (h : Models a P) (u : Levels) :
    a = .one u ↔ ∀ x, P x ↔ x = u := by
  cases a with
  | zero =>
    have n := h u
    simp only [reduceCtorEq,false_iff]
    exact fun e => n ((e u).mpr rfl)
  | one v =>
    have e : ∀ x, P x ↔ x = v := h
    rw [Report.one.injEq]
    exact ⟨fun eq => eq ▸ e,fun g => (g v).mp ((e v).mpr rfl)⟩
  | many =>
    obtain ⟨x,y,hx,hy,ne⟩ := h
    simp only [reduceCtorEq,false_iff]
    exact fun e => ne (((e x).mp hx).trans ((e y).mp hy).symm)

def combine : Report → Report → Report
  | .zero, w => w
  | w, .zero => w
  | .one x, .one y => if x = y then .one x else .many
  | _, _ => .many

theorem Models.combine (p : Models a P) (q : Models b Q) :
    Models (Report.combine a b) (fun x => P x ∨ Q x) := by
  cases a with
  | zero => exact q.congr (fun x => by simp [show ¬ P x from p x])
  | many =>
    have eq : Report.combine .many b = .many := by cases b <;> rfl
    rw [eq]
    obtain ⟨x,y,hx,hy,e⟩ := p
    exact ⟨x,y,.inl hx,.inl hy,e⟩
  | one u =>
    cases b with
    | zero => exact p.congr (fun x => by simp [show ¬ Q x from q x])
    | many =>
      obtain ⟨x,y,hx,hy,e⟩ := q
      exact ⟨x,y,.inr hx,.inr hy,e⟩
    | one v =>
      rw [Report.combine]
      split
      next eq =>
        subst v
        exact fun x => by simp only [p x,q x,or_self]
      next ne => exact ⟨u,v,.inl ((p u).mpr rfl),.inr ((q v).mpr rfl),ne⟩

def prepend (x : ℕ × ℕ) : Report → Report
  | .zero => .zero
  | .one u => .one (x :: u)
  | .many => .many

theorem Models.prepend (p : Models a P) (x : ℕ × ℕ) :
    Models (Report.prepend x a) (fun l => ∃ u, P u ∧ l = x :: u) := by
  cases a with
  | zero => exact fun _ ⟨u,h,_⟩ => p u h
  | one u =>
    intro l
    constructor
    · rintro ⟨v,h,rfl⟩
      rw [(p v).mp h]
    exact fun e => ⟨u,(p u).mpr rfl,e⟩
  | many =>
    obtain ⟨u,v,hu,hv,ne⟩ := p
    exact ⟨x :: u,x :: v,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,by simp [ne]⟩

def collect {α : Type} (f : α → Report) : List α → Report
  | [] => .zero
  | x :: xs =>
    let r := f x
    if r = .many then .many else combine r (collect f xs)

theorem collect_models {α : Type} {f : α → Report} {p : α → Levels → Prop}
    {xs : List α} (h : ∀ x ∈ xs, Models (f x) (p x)) :
    Models (collect f xs) (fun l => ∃ x ∈ xs, p x l) := by
  induction xs with
  | nil => exact fun _ => by simp
  | cons x xs ih =>
    have q := (h x List.mem_cons_self).combine (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    have e : collect f (x :: xs) = combine (f x) (collect f xs) := by
      rw [collect]
      dsimp only
      split
      next h => rw [h]; cases collect f xs <;> rfl
      rfl
    rw [e]
    exact q.congr (fun l => by simp)

end Report

end ThreePlane.Compute.LR.Certificate
