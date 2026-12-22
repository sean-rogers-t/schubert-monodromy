module

public import Schubert.FoldCramer
public import Schubert.DenseFrame

@[expose] public section

/-! # The obstruction expressed directly in the input tail matrices -/

noncomputable section
namespace Schubert.Fold
open Matrix Augmented FrameMap

variable {R K α β ι : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}
    (e : (ι × β) ≃ Out α β ι a)

omit [Fintype ι] [DecidableEq β] [DecidableEq ι] in
theorem quad_smul_raw (C : ∀ i, Matrix α (Fin (Fintype.card β - a i)) R)
    (t : R) (x : Block R α β a) (i : ι) :
    (t • x).1 *ᵥ (C i *ᵥ (t • x).2 i) = t ^ 2 • (x.1 *ᵥ (C i *ᵥ x.2 i)) := by
  rw [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,mulVec_smul,smul_mulVec,mulVec_smul,
    smul_smul,sq]

def second (C : ∀ i, Matrix α (Fin (Fintype.card β - a i)) R)
    (w : ι × β → R) : ι × β → R :=
  let x := (pack e).symm w
  fun (i,r) => (x.1 *ᵥ (C i *ᵥ x.2 i)) r

omit [Fintype ι] [DecidableEq β] [DecidableEq ι] in
theorem quad (C : ∀ i, Matrix α (Fin (Fintype.card β - a i)) R)
    (t : R) (w : ι × β → R) :
    second e C (t • w) = t ^ 2 • second e C w := by
  funext ⟨i,r⟩
  simp only [second,map_smul]
  exact congrFun (quad_smul_raw C t ((pack e).symm w) i) r

def M (z : SFrame R α β a) := raw e z.2.1 z.2.2.2

def test (z : SFrame R α β a) (b : ι × β → R) :=
  certificate (M e z) (second e z.2.2.1) b

omit [Fintype α] in
theorem determinant (k : Type*) [Field k] [Algebra k K] (z : SFrame K α β a) :
    MvPolynomial.aeval (entries z) (jacobian k (Extra α β a) e) = (M e z).det := by
  have eq : z.2.2.2 = fun i => Matrix.of fun r h =>
      equations z i (Pi.single r 1) h := by
    funext i
    ext r h
    exact coeffs z i r h
  rw [as_coords,aeval_jacobian,M,eq,raw_field]

theorem eq_iff (z : SFrame R α β a) (x : Block R α β a) (w : ι × β → R) :
    M e z *ᵥ pack e x = w ↔ ∀ i r, (x.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ x.2 i) r = w (i,r) := by
  constructor
  · intro h i r
    rw [← h, M, raw_apply]
  · intro h
    funext ⟨i,r⟩
    exact (raw_apply e _ _ x i r).trans (h i r)

theorem ker_iff (z : SFrame R α β a) (x : Block R α β a) :
    M e z *ᵥ pack e x = 0 ↔ ∀ i, x.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ x.2 i = 0 := by
  rw [eq_iff]
  exact ⟨fun h i => funext (h i),fun h i r => congrFun (h i) r⟩

theorem second_iff (z : SFrame R α β a) (x y : Block R α β a) :
    M e z *ᵥ pack e y = second e z.2.2.1 (pack e x) ↔
    ∀ i, y.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ y.2 i = x.1 *ᵥ (z.2.2.1 i *ᵥ x.2 i) := by
  rw [eq_iff]
  simp only [second,LinearEquiv.symm_apply_apply]
  exact ⟨fun h i => funext (h i),fun h i r => congrFun (h i) r⟩

theorem cert (z : SFrame K α β a) (h : Witness a z.2.1 z.2.2.2 z.2.2.1) :
    (M e z).det = 0 ∧ ∃ b, test e z b ≠ 0 := by
  obtain ⟨-,-,x,hx,hker,span,out⟩ := h
  have hn : pack e x ≠ 0 := (map_ne_zero_iff _ (pack e).injective).mpr hx
  have ha : ∀ w, M e z *ᵥ w = 0 → ∃ c : K, w = c • pack e x := by
    intro w hw
    obtain ⟨y,rfl⟩ := (pack (R:=K) e).surjective w
    obtain ⟨c,rfl⟩ := span y ((ker_iff e z y).mp hw)
    exact ⟨c,map_smul _ _ _⟩
  have hb : ¬ ∃ w, M e z *ᵥ w = second e z.2.2.1 (pack e x) := by
    rintro ⟨w,hw⟩
    obtain ⟨y,rfl⟩ := (pack (R:=K) e).surjective w
    exact out ⟨y,(second_iff e z x y).mp hw⟩
  obtain ⟨h₁,h₂⟩ := cert_of_fold _ _ (quad e z.2.2.1) _ hn ((ker_iff e z _).mpr hker) ha hb
  exact ⟨h₁,_,h₂⟩

end Schubert.Fold
