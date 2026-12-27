module

public import ThreeGlobal.RealizeTranspositions

/-!
# Quadratic characters on nontrivial quotients of a symmetric group
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv

variable {G A B Λ : Type} [Group G] [Group A] [Group B]

def HasSign (A : Type) [Group A] : Prop := ∃ χ : A →* ℤˣ, ∃ a, χ a ≠ 1

theorem descend_hom (p : G →* A) (onto : Function.Surjective p) (f : G →* B)
    (kill : ∀ g, p g = 1 → f g = 1) : ∃ χ : A →* B, ∀ g, χ (p g) = f g := by
  choose r hr using (fun a => onto a)
  have same {g h} (eq : p g = p h) : f g = f h := by
    have e := kill (g*h⁻¹) (by rw [map_mul,map_inv,eq,mul_inv_cancel])
    rwa [map_mul,map_inv,mul_inv_eq_one] at e
  let χ : A →* B := {
    toFun a := f (r a)
    map_one' := (same ((hr 1).trans (map_one p).symm)).trans (map_one f)
    map_mul' a b := (same (show p (r (a*b)) = p (r a * r b) by
      rw [map_mul,hr,hr,hr])).trans (map_mul f _ _) }
  exact ⟨χ,fun g => same (hr (p g))⟩

theorem HasSign.pull (u : HasSign A) (p : G →* A) (onto : Function.Surjective p) :
    HasSign G := by
  obtain ⟨χ,a,ne⟩ := u
  obtain ⟨g,rfl⟩ := onto a
  exact ⟨χ.comp p,g,ne⟩

variable [Fintype Λ] [Nontrivial A] {p : Perm Λ →* A}

theorem kernel_even [DecidableEq Λ] (onto : Function.Surjective p)
    (q : Perm Λ) (ker : p q = 1) : Perm.sign q = 1 := by
  have dist (x y : Λ) : p (swap x y) = p (swap (q x) (q y)) := by
    have e := congrArg p (mul_swap_eq_swap_mul q x y)
    rwa [map_mul,map_mul,ker,one_mul,mul_one] at e
  by_cases hit : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p (swap a b) = p (swap a c)
  · obtain ⟨a,b,c,ab,ac,bc,h⟩ := hit
    exact kernel_even_of_incident onto ab ac bc h ker
  have undo (x : Λ) : q (q x) = x := by
    by_cases fx : q x = x
    · rw [fx,fx]
    by_contra ne
    exact hit ⟨q x,x,q (q x),fx,(q.injective.ne fx).symm,Ne.symm ne,
      (congrArg p (swap_comm _ _)).trans (dist x (q x))⟩
  by_cases trivial : ∀ x, q x = x
  · rw [show q = 1 from Perm.ext trivial,map_one]
  obtain ⟨a,ha⟩ := not_forall.mp trivial
  have fixed_free (x : Λ) : q x ≠ x := by
    intro eq
    have xa : x ≠ a := fun h => ha (h ▸ eq)
    have xb : x ≠ q a := fun h => xa (q.injective (eq.trans h))
    exact hit ⟨x,a,q a,xa,xb,Ne.symm ha,by simpa only [eq] using dist x a⟩
  by_cases extra : ∃ c, c ≠ a ∧ c ≠ q a
  · obtain ⟨c,ca,cb⟩ := extra
    have dc := fixed_free c
    have da : q c ≠ a := fun h => cb (q.injective (h.trans (undo a).symm))
    have db := q.injective.ne ca
    have cover (e : Λ) (ea : e ≠ a) (eb : e ≠ q a) (ec : e ≠ c) : e = q c := by
      by_contra ed
      have t := conjugate_swap_eq p (swap (q c) e) (dist a c)
      rw [swap_apply_of_ne_of_ne da.symm ea.symm,
        swap_apply_of_ne_of_ne dc.symm ec.symm,swap_apply_of_ne_of_ne db.symm eb.symm,
        swap_apply_left,dist] at t
      exact (hit ⟨q a,q c,e,db.symm,eb.symm,Ne.symm ed,t⟩).elim
    have eq : q = swap c (q c) * swap a (q a) := by
      apply Perm.ext
      intro e
      rw [Perm.mul_apply]
      by_cases ea : e = a
      · rw [ea,swap_apply_left,swap_apply_of_ne_of_ne cb.symm db.symm]
      by_cases eb : e = q a
      · rw [eb,undo,swap_apply_right,swap_apply_of_ne_of_ne ca.symm da.symm]
      rw [swap_apply_of_ne_of_ne ea eb]
      by_cases ec : e = c
      · rw [ec,swap_apply_left]
      rw [cover e ea eb ec,undo,swap_apply_right]
    rw [eq,map_mul,Perm.sign_swap dc.symm,Perm.sign_swap (Ne.symm ha),neg_mul_neg,one_mul]
  have eq : q = swap a (q a) := by
    apply Perm.ext
    intro e
    by_cases ea : e = a
    · rw [ea,swap_apply_left]
    have eb : e = q a := Classical.byContradiction fun ne => extra ⟨e,ea,ne⟩
    rw [eb,undo,swap_apply_right]
  obtain ⟨t,ne⟩ := exists_ne (1 : A)
  obtain ⟨t,rfl⟩ := onto t
  apply (ne _).elim
  clear ne
  induction t using Perm.swap_induction_on with
  | one => exact map_one _
  | swap_mul t x y xy ih =>
    have pair (u : Λ) : u = a ∨ u = q a := by
      by_cases e : u = a
      · exact .inl e
      exact .inr (Classical.byContradiction fun h => extra ⟨u,e,h⟩)
    have h : swap x y = q := by
      rcases pair x with rfl|rfl <;> rcases pair y with rfl|rfl
      · exact (xy rfl).elim
      · exact eq.symm
      · exact (swap_comm _ _).trans eq.symm
      exact (xy rfl).elim
    rw [map_mul,h,ker,ih,one_mul]

theorem sign_of_permutation_quotient (onto : Function.Surjective p) : HasSign A := by
  classical
  have : Nontrivial Λ := by
    by_contra bad
    have := not_nontrivial_iff_subsingleton.mp bad
    obtain ⟨x,ne⟩ := exists_ne (1 : A)
    obtain ⟨x,rfl⟩ := onto x
    exact ne (by rw [show x = 1 from Perm.ext fun _ => Subsingleton.elim _ _,map_one])
  obtain ⟨a,b,ab⟩ := exists_pair_ne Λ
  obtain ⟨χ,s⟩ := descend_hom p onto Perm.sign (kernel_even onto)
  exact ⟨χ,p (swap a b),by rw [s,Perm.sign_swap ab]; decide⟩

end ThreePlane.Exchange.Realize
