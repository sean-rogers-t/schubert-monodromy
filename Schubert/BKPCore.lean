module

public import Schubert.PresentationShape
public import Schubert.BEval

@[expose] public section

/-! # Horizontal strips, marked rows and the first excess term -/

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

scoped instance shapeFintype (k m : ℕ) : Fintype (Shape k m) := Fintype.ofFinite _

abbrev Mat (k m : ℕ) := Matrix (Shape k m) (Shape k m) ℤ

def empty (k m : ℕ) : Shape k m := ⟨0,antitone_const,fun _ => Nat.zero_le _⟩
def rect (k m : ℕ) : Shape k m := ⟨fun _ => m,antitone_const,fun _ => le_rfl⟩

variable {k m : ℕ}

def Step (p : ℕ) (x y : Shape k m) : Prop :=
  (∀ i, x.val i ≤ y.val i) ∧ (∀ i j, i < j → y.val j ≤ x.val i) ∧
  (∑ i, y.val i) = (∑ i, x.val i) + p

def rows (x y : Shape k m) := Finset.univ.filter fun i => x.val i < y.val i

def H (p : ℕ) : Mat k m := Matrix.of fun x y => if Step p x y then 1 else 0

def W : Mat k m := Matrix.of fun x y =>
  if Step 1 x y then ∑ i ∈ rows x y, (i.val : ℤ) else 0

def E (p : ℕ) : Mat k m := Matrix.of fun x y =>
  if Step (p+1) x y then ((rows x y).card : ℤ) - 1 else 0

def product {s : ℕ} (b : Fin s → ℕ) : Mat k m :=
  (List.ofFn (fun j => (H (k:=k) (m:=m) (b j)))).prod

end Schubert.KP
