module

public import Schubert.PenIndex

@[expose] public section

/-! # One index-two point over each nontransverse input

Both the square chart and the ordinary charts here are open embeddings
into the whole incidence of actual solution planes. This excludes
unseen local branches. The argument is independent of any choice of
topology on the set of marked lines.
-/

noncomputable section
namespace Schubert.OneInput
open Topology Filter PenFlag PenMember FrameMap Analytic PenSolutions Intrinsic Global

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}
    (i : ι) [DecidablePred (slots α β a i)]
    (x v : TgtIdx α β a → ℂ) (h : Adapted i x v)

/-- Affine coordinate in the geometric base. -/
def param (t : ℂ) : Base (flagOf i x v h) :=
  ⟨member i x v h (some t),member_belongs i x v h _⟩

abbrev localSpace :=
  {p : ℂ × SolutionsGr ℂ α β // IsSolution (affineFrame i x v p.1) p.2}

def intoTotal (r : localSpace i x v) : Total (flagOf i x v h) :=
  ⟨(param i x v h r.val.1,r.val.2),r.property⟩

theorem intoTotal_open : IsOpenEmbedding (intoTotal i x v h) := by
  let P := flagOf i x v h
  let S : Set (Base P × SolutionsGr ℂ α β) := {q | meets (a:=a) q.1.val q.2}
  exact ((PenParam.affine_open i x v h).prodMap IsOpenEmbedding.id).restrictPreimage S

variable [Fintype ι]

theorem ramification (b : ℂ) {d : ℕ} {H : SolutionsGr ℂ α β}
    (germ : SimpleGerm (affineFrame i x v) b d H) :
    let P := flagOf i x v h
    let B := param i x v h b
    ∃ z : Total P, projection P z = B ∧ z.val.2 = H ∧ IndexTwo (projection P) z ∧
      ∀ y, projection P y = B → y ≠ z → IsLocalHomeomorphOn (projection P) {y} := by
  obtain ⟨_,A,W,eq,_,cw,signed⟩ := germ
  let P := flagOf i x v h
  let g := param i x v h
  let R := fun t => IsSolution (affineFrame i x v t)
  have ev : ∀ᶠ s in 𝓝 (0:ℂ), ContinuousAt A s ∧ (s ≠ 0 → A s ≠ A (-s)) ∧
      (∀ j, A s ≠ W j (b+s^2)) ∧
      (∀ X, R (b+s^2) X ↔ X = A s ∨ X = A (-s) ∨ ∃ j, X = W j (b+s^2)) :=
    signed.mono fun _ hs => ⟨hs.1,hs.2.1,hs.2.2.2⟩
  obtain ⟨U,op,zero,ok,emb⟩ := PenDisk.embed R b A W ev (fun j => (cw j).self_of_nhds.1)
  let f : U → localSpace i x v := fun s => ⟨(b+s.val^2,A s.val),ok s⟩
  let e := intoTotal i x v h
  let z := e (f ⟨0,zero⟩)
  have h0 : projection P z = g b := by
    change g (b+(0:ℂ)^2) = g b
    simp
  have hi : Function.Injective (fun j => W j b) := by simpa using signed.self_of_nhds.2.2.1
  have hop : IsOpenEmbedding g := PenParam.affine_open i x v h
  refine ⟨z,h0,eq,⟨g ∘ (Homeomorph.addLeft b),U,zero,e ∘ f,
    hop.comp (Homeomorph.addLeft b).isOpenEmbedding,op,
    (intoTotal_open i x v h).comp emb,rfl,fun _ => rfl⟩,?_⟩
  intro y hy ne
  have sol : R b y.val.2 := by
    have r : meets (a:=a) (projection P y).val y.val.2 := y.property
    rw [hy] at r
    exact r
  have desc : R b y.val.2 ↔ y.val.2 = A 0 ∨ y.val.2 = A 0 ∨ ∃ j, y.val.2 = W j b := by
    simpa only [neg_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
      ev.self_of_nhds.2.2.2 y.val.2
  have n : y.val.2 ≠ A 0 := fun hA => ne (Subtype.ext (Prod.ext (hy.trans h0.symm) hA))
  obtain ⟨j,hj⟩ := ((desc.mp sol).resolve_left n).resolve_left n
  obtain ⟨V,opV,hV,sec,hsec⟩ := PenDisk.ordinary R b A W ev cw hi j
  let w : V → localSpace i x v := fun t => ⟨(t.val,W j t.val),sec t⟩
  have start : y = (e ∘ w) ⟨b,hV⟩ := Subtype.ext (Prod.ext hy hj)
  rw [start]
  exact ordinary_of_section (projection P) (e ∘ w) ((intoTotal_open i x v h).comp hsec)
    (hop.comp opV.isOpenEmbedding_subtypeVal) _

end Schubert.OneInput
