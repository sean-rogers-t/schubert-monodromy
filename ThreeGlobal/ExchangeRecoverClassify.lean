module

public import ThreeGlobal.ExchangeRecoverTower
public import ThreeGlobal.RealizeTower

/-!
# The tower list is a complete invariant of permutation actions
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Realize

variable {G H Ω Ψ Λ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
  {xs ys : List (ℕ × ℕ)}

private theorem point_same (hp : ∃ x : Ω, ∀ y, y = x) (hq : ∃ x : Ψ, ∀ y, y = x) :
    ∃ f, SameAction π ρ f := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  let f : Ω ≃ Ψ := ⟨fun _ => y,fun _ => x,fun z => (hx z).symm,fun z => (hy z).symm⟩
  exact ⟨f,fun _ => ⟨1,fun _ => (hy _).symm⟩,fun _ => ⟨1,fun _ => (hy _).symm⟩⟩

/-- Every level is compared as an action, including the two transport
directions and all independent choices across fibers. -/
theorem Tower.same_of_eq (a : Tower π xs) (b : Tower ρ ys) (eq : xs = ys) :
    ∃ f, SameAction π ρ f := by
  induction a generalizing H Ψ ys with
  | point one =>
    subst ys
    cases b with
    | point other => exact point_same one other
  | @layer G Ω Q I Λ _ _ _ _ π q j e xs prev lo hi stage ih =>
    cases b with
    | point => contradiction
    | @layer _ _ P J Γ _ _ _ _ _ h k d ys before low high alt =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨count,rfl⟩ := Prod.mk.inj head
      obtain ⟨f,hf⟩ := ih before tail
      obtain ⟨c,hc⟩ := subset_relabel (Fintype.equivOfCardEq count) j
      have left := (wrap_iff.mpr stage).same
      have right := (wrap_iff.mpr alt).same
      exact ⟨_,((left.trans (wreath_left hf _)).trans (wreath_right h hc)).trans right.symm⟩

theorem Tower.classifies (a : Tower π xs) (b : Tower ρ ys) :
    xs = ys ↔ ∃ f, SameAction π ρ f :=
  ⟨a.same_of_eq b,fun ⟨_,s⟩ => a.unique_of_same b s⟩

theorem tower_subset [Fintype Λ] {j : ℕ} (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    Tower (subsetAction Λ j) [(Fintype.card Λ,j)] := by
  let p := MonoidHom.id (Perm Unit)
  have one : ∃ i : Unit, ∀ x, x = i := ⟨(),fun _ => rfl⟩
  have h : Tower p [] := .point one
  obtain ⟨e,eq⟩ := point_wreath (q := p) (subsetAction Λ j) one
  exact (Tower.layer h lo hi (wrap_iff.mp (wreath_wrap _ _))).transfer eq

theorem tower_exists (xs : List (ℕ × ℕ)) (h : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    ∃ (G Ω : Type) (_ : Group G) (π : G →* Perm Ω), Tower π xs := by
  induction xs with
  | nil =>
    exact ⟨_,_,_,MonoidHom.id (Perm Unit),.point ⟨(),fun _ => rfl⟩⟩
  | cons k xs ih =>
    obtain ⟨N,j⟩ := k
    obtain ⟨G,I,_,q,t⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have := t.full.finite
    let := Fintype.ofFinite I
    obtain ⟨lo,hi⟩ := h (N,j) List.mem_cons_self
    have st := Tower.layer t (j := j) lo
      (show 2*j ≤ Fintype.card (Fin N) by rw [Fintype.card_fin]; exact hi)
      (wrap_iff.mp (wreath_wrap q _))
    rw [Fintype.card_fin] at st
    exact ⟨_,_,_,_,st⟩

def towerDegree (xs : List (ℕ × ℕ)) : ℕ := (xs.map fun k => k.1.choose k.2).prod

theorem Tower.degree (t : Tower π xs) : Nat.card Ω = towerDegree xs := by
  induction t with
  | point one =>
    obtain ⟨x,hx⟩ := one
    let e : _ ≃ Unit := ⟨fun _ => (),fun _ => x,fun z => (hx z).symm,fun _ => rfl⟩
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_unit]
    rfl
  | @layer G Ω Q I Λ _ _ _ _ π q j e xs prev lo hi stage ih =>
    rw [Nat.card_congr e,Nat.card_prod,ih,Nat.mul_comm,subset_degree (Equiv.refl _)]
    rfl

end ThreePlane.Exchange.Wreath
