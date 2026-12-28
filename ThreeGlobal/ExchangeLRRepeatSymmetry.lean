module

public import ThreeGlobal.ExchangeLRJointFast

/-!
# Relabelings of the star

The same permutation relabels the representation, every subpacket, and
every entry of the rank vectors. It preserves algebraic independence,
intersections, containment, and both arguments of the Euler pairing.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Repeat

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r : VectorZ ι n}

def row (z : VectorZ ι n) (i : ι) (j : Fin (n+1)) := z (some (i,j))

def Grouped (r z : VectorZ ι n) : Prop := ∀ i j, row r i = row r j → row z i = row z j

theorem grouped_self (r : VectorZ ι n) : Grouped r r := fun _ _ e => e

theorem grouped_dims (r : VectorZ ι n) : Grouped r (dims ι n) := fun _ _ _ => rfl

theorem Grouped.add {z u : VectorZ ι n} (a : Grouped r z) (b : Grouped r u) :
    Grouped r (z+u) := by
  intro i j h
  exact congrArg₂ (·+·) (a i j h) (b i j h)

theorem Grouped.sub {z u : VectorZ ι n} (a : Grouped r z) (b : Grouped r u) :
    Grouped r (z-u) := by
  intro i j h
  exact congrArg₂ (·-·) (a i j h) (b i j h)

variable (σ : Equiv.Perm ι)

def change (z : VectorZ ι n) : VectorZ ι n
  | none => z none
  | some (i,j) => z (some (σ i,j))

theorem change_sub (x y : VectorZ ι n) :
    change σ (x-y) = change σ x - change σ y := by
  funext v
  rcases v with _|⟨i,j⟩ <;> rfl

theorem change_dims : change σ (dims ι n) = dims ι n := by
  funext v
  rcases v with _|⟨i,j⟩ <;> rfl

theorem change_euler [Fintype ι] (x y : VectorZ ι n) :
    euler (change σ x) (change σ y) = euler x y := by
  rw [euler_arms,euler_arms]
  exact congrArg (x none * y none + ·)
    (Equiv.sum_comp σ (fun i => armForm (row x i) (row y i) (y none)))

def packet (X : Packet ι n L) : Packet ι n L
  | none => X none
  | some (i,j) => X (some (σ i,j))

theorem rank_packet (X : Packet ι n L) : rk (packet σ X) = change σ (rk X) := by
  funext v
  rcases v with _|⟨i,j⟩ <;> rfl

theorem packet_inter (X Y : Packet ι n L) :
    packet σ X ⊓ packet σ Y = packet σ (X ⊓ Y) := by
  funext v
  rcases v with _|⟨i,j⟩ <;> rfl

theorem packet_le {X Y : Packet ι n L} (h : X ≤ Y) : packet σ X ≤ packet σ Y := by
  rintro (_|⟨i,j⟩)
  · exact h none
  exact h (some (σ i,j))

def entry : Entry ι n → Entry ι n
  | ⟨(i,none),r,c⟩ => ⟨(σ i,none),r,c⟩
  | ⟨(i,some j),r,c⟩ => ⟨(σ i,some j),r,c⟩

theorem entry_inj : Function.Injective (entry (n := n) σ) := by
  apply Function.LeftInverse.injective (g := entry σ.symm)
  rintro ⟨⟨i,_|j⟩,x,y⟩ <;> simp [entry] <;> rfl

theorem free (h : AlgebraicIndependent K (entries ar)) :
    AlgebraicIndependent K (entries (ar ∘ σ)) := by
  have e : entries (ar ∘ σ) = entries ar ∘ entry σ := by
    funext t
    rcases t with ⟨⟨i,_|j⟩,x,y⟩ <;> rfl
  rw [e]
  exact h.comp _ (entry_inj σ)

def move (X : Fiber ar r) : Fiber (ar ∘ σ) (change σ r) :=
  ⟨packet σ X.val,by
    rintro ⟨i,_|j⟩
    · exact X.property.1 (σ i,none)
    exact X.property.1 (σ i,some j),by rw [rank_packet,X.property.2]⟩

variable [DecidableEq ι] {i j : ι}

theorem Grouped.swap {z : VectorZ ι n} (g : Grouped r z) (h : row r i = row r j) :
    change (Equiv.swap i j) z = z := by
  funext v
  rcases v with _|⟨a,b⟩
  · rfl
  change row z (Equiv.swap i j a) b = row z a b
  by_cases hi : a = i
  · rw [hi,Equiv.swap_apply_left,g _ _ h]
  by_cases hj : a = j
  · rw [hj,Equiv.swap_apply_right,g _ _ h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem eq_row {z : VectorZ ι n} (h : change (Equiv.swap i j) z ≤ z) :
    row z i = row z j := by
  funext b
  have hi : row z (Equiv.swap i j i) b ≤ row z i b := h (some (i,b))
  have hj : row z (Equiv.swap i j j) b ≤ row z j b := h (some (j,b))
  rw [Equiv.swap_apply_left] at hi
  rw [Equiv.swap_apply_right] at hj
  exact le_antisymm hj hi

end ThreePlane.Compute.LR.Repeat
