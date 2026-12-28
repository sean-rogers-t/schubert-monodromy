module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The four-weight length statistic and its reduction. -/

@[expose] public section
namespace ThreePlane.Compute.Four

variable {ι : Type} {S : Finset ι} {f g : ι → ℕ} {m : ℕ}

/-- A threshold formulation of the minimum over the four weights and
their complements. -/
def Margin (S : Finset ι) (f : ι → ℕ) (w t : ℕ) : Prop :=
  ∀ i ∈ S, t ≤ f i ∧ f i + t ≤ w

theorem uniform (card : S.card = 4) (total : ∑ i ∈ S, f i = 2*m)
    (light : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u + f v ≤ m) :
    ∀ i ∈ S, f i + f i = m := by
  classical
  obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,e⟩ := Finset.card_eq_four.mp card
  subst S
  have a := light x (by simp) y (by simp) xy
  have b := light x (by simp) z (by simp) xz
  have c := light x (by simp) w (by simp) xw
  have d := light y (by simp) z (by simp) yz
  have e := light y (by simp) w (by simp) yw
  have h := light z (by simp) w (by simp) zw
  simp [xy,xz,xw,yz,yw,zw] at total
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro i (rfl|rfl|rfl|rfl) <;> omega

theorem preserve (card : S.card = 4) (total : ∑ i ∈ S, f i = 2*(m+1))
    {u v : ι} (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) (heavy : m+1 < f u + f v)
    (du : g u + 1 = f u) (dv : g v + 1 = f v)
    (same : ∀ i, i ≠ u → i ≠ v → g i = f i) (t : ℕ) :
    Margin S g m t ↔ Margin S f (m+1) t := by
  classical
  let R := (S.erase u).erase v
  have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨ne.symm,hv⟩
  have rem : R.card = 2 := by
    simp only [R,Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu,card]
  obtain ⟨x,y,xy,hR⟩ := Finset.card_eq_two.mp rem
  have hx : x ∈ R := hR.symm ▸ (by simp : x ∈ ({x,y} : Finset ι))
  have hy : y ∈ R := hR.symm ▸ (by simp : y ∈ ({x,y} : Finset ι))
  have gx := same x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  have gy := same y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Finset.mem_erase.mp hy).1
  have es : S = {u,v,x,y} := by
    rw [← hR]
    unfold R
    rw [Finset.insert_erase hv', Finset.insert_erase hu]
  have et : f u + (f v + (f x + f y)) = 2*(m+1) := by
    have s1 := Finset.add_sum_erase _ f hu
    have s2 := Finset.add_sum_erase _ f hv'
    have s3 : ∑ i ∈ R, f i = f x + f y := by rw [hR]; simp [xy]
    rw [← s3,show f v + ∑ i ∈ R, f i = _ from s2,s1,total]
  rw [es]
  simp only [Margin,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  omega

end ThreePlane.Compute.Four
