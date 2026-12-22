module

public import Schubert.PenConclusion
public import Schubert.PenGraph

@[expose] public section

/-! # General fixed inputs first, general flag second

After choosing a general stationary tuple, the actual good flags are
still dense and open for that tuple. Their bounds alone matter.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember PenZariski Global FrameMap Analytic Divisorial
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

/-- The same action with the base membership proofs in the other order. -/
theorem FullMonodromy.symmetric {P : Flag ℂ α β a i} {d : ℕ} (hm : FullMonodromy P d) :
    Symmetric P d := by
  obtain ⟨pc,cov,all⟩ := hm
  have c : IsCoveringMap (cover P) :=
    (cov.comp_homeomorph (exchangeTotal P).symm).homeomorph_comp (exchange P).symm
  refine ⟨(exchange P).symm.pathConnectedSpace,c,?_⟩
  intro b
  let t := exchange P b
  obtain ⟨fin,cnt,sur,_⟩ := all t
  let e : (restriction P ⁻¹' {t}) ≃ (cover P ⁻¹' {b}) :=
    { toFun u := ⟨exchangeTotal P u.val,
        congrArg (exchange P).symm (show restriction P u.val = t from u.property)⟩
      invFun u := ⟨(exchangeTotal P).symm u.val,
        congrArg (exchange P) (show cover P u.val = b from u.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have action : Function.Surjective (c.monodromyPerm b) :=
    full_transfer cov c (exchangeTotal P) (exchange P).symm
      (exchangeTotal P).continuous (exchange P).symm.continuous (fun _ => rfl)
      t e (fun _ => rfl) sur
  exact ⟨Finite.of_equiv _ (sheets P t),(Nat.card_congr (sheets P t)).symm.trans cnt,
    action,(identify P b).permCongrHom.surjective.comp action⟩

variable [Fintype ι]

/-- Ordered generality. The inner set of flags uses only their bounds.
It is defined as a cylinder over the unused coordinates, avoiding a
second encoding of the two-step flag variety. -/
def InOrder (i : ι) (d : ℕ) : Prop :=
  ∃ S : Set (Fixed α β a i), S.Nonempty ∧ FixedOpen S ∧
    (∀ T, FixedOpen T → T.Nonempty → (S ∩ T).Nonempty) ∧
    ∀ F ∈ S, SliceFull F d ∧
      ∃ U : Set (Flag ℂ α β a i), General U ∧
        (∀ P Q, P.lo = Q.lo → P.hi = Q.hi → (P ∈ U ↔ Q ∈ U)) ∧
        ∀ P ∈ U, PencilTheorem (withStationary F P) d

theorem in_order (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) (i : ι) :
    InOrder (α:=α) (β:=β) (a:=a) i (sheetCount ℂ α β a hk) := by
  obtain ⟨U,⟨nu,op,dense⟩,ok⟩ := main hk hm pos cap total i
  refine ⟨stationary '' U,nu.image _,stationary_open op,?_,?_⟩
  · rintro V hv ⟨F,hF⟩
    obtain ⟨R,r,s⟩ := dense _ hv.preimage ⟨withStationary F nu.choose,hF⟩
    exact ⟨_,⟨R,r,rfl⟩,s⟩
  rintro _ ⟨P,hP,rfl⟩
  let F := stationary P
  let V := withStationary F ⁻¹' U
  have nv : V.Nonempty := ⟨P,hP⟩
  have ov := freeze_open F op
  refine ⟨enlarge hk hm cap total P (ok P hP).monodromy.symmetric,
    V,⟨nv,ov,fun T ht nt => opens_meet ℂ hk pos cap
      ((openFlags_iff _).mpr ov) ((openFlags_iff _).mpr ht) nv nt⟩,?_,fun _ h => ok _ h⟩
  intro R T lo hi
  have eq : withStationary F R = withStationary F T := PenFlag.Flag.ext lo hi rfl
  change withStationary F R ∈ U ↔ withStationary F T ∈ U
  rw [eq]

end Schubert.OneInput

namespace Schubert.Special
open OneInput Presentation

theorem pencil_ordered (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    letI : NeZero k := ⟨hk.ne'⟩
    let d := (integrate k m (∏ i, sigma k m (a i))).toNat
    ∀ i : Fin s, InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d := by
  let : NeZero k := ⟨hk.ne'⟩
  have hk' : 0 < Fintype.card (Fin k) := by simpa
  have hm' : 0 < Fintype.card (Fin m) := by simpa
  have cap' : ∀ i, a i ≤ Fintype.card (Fin m) := by simpa
  have total' : ∑ i, a i = Fintype.card (Fin k) * Fintype.card (Fin m) := by simpa
  intro d i
  have h := in_order hk' hm' pos cap' total' i
  rw [count hk' hm' cap' total' ℂ,Fintype.card_fin,Fintype.card_fin] at h
  unfold d
  rw [degree_formula,Int.toNat_natCast]
  exact h

end Schubert.Special
