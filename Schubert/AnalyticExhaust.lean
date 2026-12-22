module

public import Schubert.AnalyticCover

@[expose] public section

/-! # Exhausting a finite fiber using local sections

Sections continuous at their center give openness. An open map of
constant finite cardinality from a Hausdorff space has exactly one
nearby point in each of a fixed family of disjoint neighborhoods.
For a continuous map these give genuine inverse charts, without
compactness, properness or a choice of global trivialization.
-/

namespace Schubert.Analytic
open Set Topology Filter

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

theorem open_of_sections (f : E → B)
    (sections : ∀ x : E, ∃ s : B → E, s (f x) = x ∧ ContinuousAt s (f x) ∧
      ∀ᶠ b in 𝓝 (f x), f (s b) = b) : IsOpenMap f := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,h,hs,right⟩ := sections x
  have mem : ∀ᶠ b in 𝓝 (f x), s b ∈ V := hs.preimage_mem_nhds (hV.mem_nhds (h.symm ▸ hx))
  exact (mem.and right).mono fun _ hh => ⟨_,hh.1,hh.2⟩

theorem local_of_constant [T2Space E] (f : E → B) (hf : Continuous f) (op : IsOpenMap f)
    (d : ℕ) (count : ∀ b : B, Finite {x // f x = b} ∧ Nat.card {x // f x = b} = d) :
    IsLocalHomeomorph f := by
  classical
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let F (y : B) := f ⁻¹' ({y} : Set B)
  have fin (y : B) : Finite (F y) := (count y).1
  have card (y : B) : Nat.card (F y) = d := (count y).2
  obtain ⟨V,hV,disj⟩ := Set.Finite.t2_separation (s:=F (f x)) (fin _)
  let U := ⋂ z : F (f x), f '' V z.val
  have ho : IsOpen U := isOpen_iInter_of_finite fun z => op _ (hV z.val).2
  have hu : f x ∈ U := mem_iInter.mpr fun z => ⟨z.val,(hV z.val).1,z.property⟩
  let W := V x ∩ f ⁻¹' U
  have hw : IsOpen W := (hV x).2.inter (ho.preimage hf)
  refine ⟨W,hw.mem_nhds ⟨(hV x).1,hu⟩,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hf.comp continuous_subtypeVal,injOn_iff_injective.mp ?_,op.domRestrict hw⟩⟩
  intro a ha b hb eq
  choose u h using fun z : F (f x) => mem_iInter.mp ha.2 z
  let p (z : F (f x)) : F (f a) := ⟨u z,(h z).2⟩
  have inj : Function.Injective p := by
    intro z t e
    apply Subtype.ext
    apply disj.elim z.property t.property
    intro hd
    have eu : u z = u t := congrArg Subtype.val e
    exact disjoint_left.mp hd (eu ▸ (h z).1) (h t).1
  let := Fintype.ofFinite (F (f x))
  let := Fintype.ofFinite (F (f a))
  have ce : Fintype.card (F (f x)) = Fintype.card (F (f a)) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,card,card]
  have sur := (Finite.injective_iff_surjective_of_equiv (f:=p)
    (Fintype.equivOfCardEq ce)).mp inj
  have one (t : E) (ht : t ∈ V x) (e : f t = f a) : t = u ⟨x,rfl⟩ := by
    obtain ⟨z,hz⟩ := sur ⟨t,e⟩
    have uz : u z = t := congrArg Subtype.val hz
    have zx : z = ⟨x,rfl⟩ := by
      apply Subtype.ext
      apply disj.elim z.property (show x ∈ F (f x) from rfl)
      exact fun hd => disjoint_left.mp hd (h z).1 (uz.symm ▸ ht)
    rw [← zx,uz]
  exact (one a ha.1 rfl).trans (one b hb.1 eq.symm).symm

theorem cover_of_sections [T2Space E] (f : E → B) (hf : Continuous f)
    (sections : ∀ x : E, ∃ s : B → E, s (f x) = x ∧ ContinuousAt s (f x) ∧
      ∀ᶠ b in 𝓝 (f x), f (s b) = b ∧ ContinuousAt s b)
    (d : ℕ) (count : ∀ b : B, Finite {x // f x = b} ∧ Nat.card {x // f x = b} = d) :
    IsCoveringMap f := by
  have op : IsOpenMap f := open_of_sections f (by
    intro x
    obtain ⟨s,h,hs,hb⟩ := sections x
    exact ⟨s,h,hs,hb.mono fun _ hy => hy.1⟩)
  exact cover_of_constant f (local_of_constant f hf op d count) d count

end Schubert.Analytic
