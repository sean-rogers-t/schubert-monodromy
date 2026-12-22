module

public import Schubert.PenSchemeInput
public import Schubert.PenSchemeColumns

@[expose] public section

/-!
# Openness in arbitrary affine families of Grassmannians

Lift the columns at one flag to sections of the universal submodules.
A product of determinants keeps the lifted columns independent in
all factors. Intersect with the nonvanishing locus of a regular
function supplied by the matrix openness criterion.
-/

noncomputable section
namespace Schubert.PenScheme
open Global PenFlag PenZariski Module Descent

variable {K R α β ι : Type} [Field K] [CommRing R] [Algebra K R]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}

private theorem family (B : Inputs R α β (ranks α β a i)) (φ : R →ₐ[K] K)
    (D : Frames K α β a i) (h : Admissible D)
    (eq : mapInputs φ.toRingHom B = inputs (flag D h)) :
    ∃ F : (R →ₐ[K] K) → Frames K α β a i, Regular F ∧ F φ = D ∧
      ∃ r : R, φ r ≠ 0 ∧ ∀ (ψ : R →ₐ[K] K) (Q : PenFlag.Flag K α β a i),
        ψ r ≠ 0 → mapInputs ψ.toRingHom B = inputs Q →
          ∃ g : Admissible (F ψ), flag (F ψ) g = Q := by
  classical
  have over := map_inputs _ _ _ eq
  obtain ⟨L,hl,el,p,np,lp⟩ := lift_frame (B none) φ D.1 h.lower (over none).symm
  obtain ⟨M,hm,em,q,nq,mq⟩ := lift_frame (B (some none)) φ D.2.1 h.upper (over (some none)).symm
  choose N hn en r nr rn using fun j : {j // j ≠ i} =>
    lift_frame (B (some (some j))) φ (D.2.2 j) (h.fixed j) (over (some (some j))).symm
  let A (ψ : R →ₐ[K] K) := fun j => N j ψ
  let F (ψ : R →ₐ[K] K) : Frames K α β a i := (L ψ,M ψ,A ψ)
  have regular : Regular A := regular_pi hn
  refine ⟨F,hl.pair (hm.pair regular),Prod.ext el (Prod.ext em (funext en)),
    p*q*∏ j, r j,?_,?_⟩
  · rw [map_mul,map_mul,map_prod]
    exact mul_ne_zero (mul_ne_zero np nq) (Finset.prod_ne_zero_iff.mpr (fun j _ => nr j))
  intro ψ Q ne eq'
  rw [map_mul,map_mul,map_prod] at ne
  have matchQ := map_inputs _ _ _ eq'
  obtain ⟨il,rl⟩ := lp ψ (left_ne_zero_of_mul (left_ne_zero_of_mul ne))
  obtain ⟨im,rm⟩ := mq ψ (right_ne_zero_of_mul (left_ne_zero_of_mul ne))
  have fixed (j) := rn j ψ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ne) j
    (Finset.mem_univ _))
  have lo : LinearMap.range (L ψ) = Q.lo := rl.trans (matchQ none)
  have hi : LinearMap.range (M ψ) = Q.hi := rm.trans (matchQ (some none))
  have sub : LinearMap.range (L ψ) ≤ LinearMap.range (M ψ) := by rw [lo,hi]; exact Q.lt.le
  exact ⟨⟨il,im,fun j => (fixed j).1,sub⟩,PenFlag.Flag.ext lo hi
    (funext fun j => (fixed j).2.trans (matchQ (some (some j))))⟩

theorem affine_test {U : Set (PenFlag.Flag K α β a i)} (u : OpenFlags U)
    (B : Inputs R α β (ranks α β a i)) (φ : R →ₐ[K] K)
    (P : PenFlag.Flag K α β a i) (mem : P ∈ U) (eq : mapInputs φ.toRingHom B = inputs P) :
    ∃ r : R, φ r ≠ 0 ∧ ∀ (ψ : R →ₐ[K] K) (Q : PenFlag.Flag K α β a i),
      ψ r ≠ 0 → mapInputs ψ.toRingHom B = inputs Q → Q ∈ U := by
  classical
  obtain ⟨x,v,h,rfl⟩ := flagOf_surjective P
  let D := duplicate (a:=a) i (Sum.elim x v)
  have hd : Admissible D := duplicate_admissible x v h
  obtain ⟨F,reg,init,r,nr,ok⟩ := family B φ D hd eq
  let e := (finBasis K (Frames K α β a i)).equivFun
  obtain ⟨p,hp,good⟩ := matrixOpen_of_openFlags u _ e D hd mem
  obtain ⟨s,hs⟩ := reg.polynomial e.toLinearMap p
  refine ⟨r*s,?_,fun ψ Q ne hQ => ?_⟩
  · rw [map_mul,← hs,init]
    exact mul_ne_zero nr hp
  rw [map_mul,← hs] at ne
  obtain ⟨g,rfl⟩ := ok ψ Q (left_ne_zero_of_mul ne) hQ
  exact good _ g (right_ne_zero_of_mul ne)

end Schubert.PenScheme
