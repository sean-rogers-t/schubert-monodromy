import checks.PartitionStatement
import checks.ThreeGlobalRaw
import ThreeGlobal.ExchangeClassifier

/-!
# Check the executable against explicit flags and exact permutation images
-/

noncomputable section
namespace OrdinarySchubert.Partitions

open Equiv
open ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute
open ThreePlane.Exchange ThreePlane.Exchange.Letters ThreePlane.Exchange.Wreath
open ThreePlane.Exchange.Realize

variable {Ω I Λ G H : Type} [Group G] [Group H] {j : ℕ}
  {π : G →* Perm Ω} {q : H →* Perm I} {xs : List (ℕ × ℕ)}

private theorem layer_image [Fintype I] [Fintype Λ] {e : Ω ≃ I × Subsets Λ j}
    (w : Wrap π q (subsetAction Λ j) e) (p : Perm Ω) :
    (∃ g, π g = p) ↔ ∃ δ, (∃ h, q h = δ) ∧ ∃ σ : I → Perm Λ, ∀ x,
      (e (p x)).1 = δ (e x).1 ∧
      ∀ u, u ∈ (e x).2.val ↔ σ (e x).1 u ∈ (e (p x)).2.val := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨d,s,t⟩ := w.forward g
    refine ⟨q d,⟨d,rfl⟩,s,fun x => ?_⟩
    obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
    erw [e.apply_symm_apply,t i y]
    exact ⟨rfl,fun u => by simp only [subsetAction_apply,mem_subsetPerm,symm_apply_apply]⟩
  rintro ⟨_,⟨d,rfl⟩,s,t⟩
  obtain ⟨g,hg⟩ := w.backward d s
  refine ⟨g,?_⟩
  obtain ⟨_,_,uniq⟩ := every_choice e (q d) s
  refine (uniq (π g) ?_).trans (uniq p t).symm
  intro x
  obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
  erw [e.apply_symm_apply,hg i y]
  exact ⟨rfl,fun u => by simp only [subsetAction_apply,mem_subsetPerm,symm_apply_apply]⟩

theorem to_indexed (h : Tower π xs) : Indexed (fun p => ∃ g, π g = p) xs := by
  induction h with
  | point one =>
    refine .point one (fun p => ⟨1,Equiv.ext fun x => ?_⟩)
    obtain ⟨_,hx⟩ := one
    exact (hx _).trans (hx _).symm
  | @layer _ _ _ _ _ _ _ _ _ _ _ _ e _ _ lo hi stage ih =>
    exact .step ih lo hi e (layer_image (wrap_iff.mpr stage))

/-- Every indexed predicate itself comes from a tower representation.
No group closure condition on that predicate is an extra input. -/
theorem representation {A : Perm Ω → Prop} (t : Indexed A xs) :
    ∃ (G : Type) (_ : Group G) (π : G →* Perm Ω), Tower π xs ∧ A = (fun p => ∃ g, π g = p) := by
  induction t with
  | @point Ω A one all =>
    refine ⟨Perm Ω,inferInstance,MonoidHom.id _,.point one,?_⟩
    exact funext fun p => propext ⟨fun _ => ⟨p,rfl⟩,fun _ => all p⟩
  | @step Ω I Λ _ _ j A Q xs _ lo hi e image ih =>
    obtain ⟨G,g,q,old,rfl⟩ := ih
    let W := wreathGroup q (subsetAction Λ j)
    let ρ := e.symm.permCongrHom.toMonoidHom.comp W.subtype
    have w : Wrap ρ q (subsetAction Λ j) e := by
      have eq (g : W) (z : I × Subsets Λ j) : e (ρ g (e.symm z)) = g.val z := by
        change e (e.symm.permCongr g.val (e.symm z)) = _
        simp only [permCongr_apply,symm_symm,apply_symm_apply]
      constructor
      · intro g
        obtain ⟨a,p,hp⟩ := g.property
        exact ⟨a,p,fun i y => (eq g (i,y)).trans (hp i y)⟩
      intro a p
      obtain ⟨g,hg⟩ := (wreath_wrap q (subsetAction Λ j)).backward a p
      exact ⟨g,fun i y => (eq g (i,y)).trans (hg i y)⟩
    exact ⟨W,inferInstance,ρ,.layer old lo hi (wrap_iff.mp w),
      funext fun p => propext ((image p).trans (layer_image w p).symm)⟩

theorem indexed_iff :
    Indexed (fun p => ∃ g, π g = p) xs ↔ Tower π xs := by
  refine ⟨fun t => ?_,to_indexed⟩
  obtain ⟨H,h,ρ,r,he⟩ := representation t
  have eq (p : Perm Ω) : (∃ g, π g = p) ↔ ∃ h, ρ h = p := iff_of_eq (congrFun he p)
  refine r.transfer (f := Equiv.refl _) ⟨fun u => ?_,fun g => ?_⟩
  · obtain ⟨g,w⟩ := (eq _).mpr ⟨u,rfl⟩
    exact ⟨g,fun x => DFunLike.congr_fun w.symm x⟩
  obtain ⟨u,w⟩ := (eq _).mp ⟨g,rfl⟩
  exact ⟨u,fun x => DFunLike.congr_fun w x⟩

variable (K : Type) [Field K] [CharZero K] (k m : ℕ) (l : List (List ℕ))

omit [CharZero K] in
theorem point_count :
    Nat.card (Points K k m l) = genericDegree K (k+m) m (rows k l) := by
  change Nat.card (ExplicitFlagAudit.PL m (rows k l)
    (ExplicitFlagAudit.columns K (Fin l.length) (k+m))) = _
  rw [ExplicitFlagAudit.columns_eq]
  rfl

theorem finite_points (h : Fits k m l) : Finite (Points K k m l) := by
  change Finite (ExplicitFlagAudit.PL m (rows k l)
    (ExplicitFlagAudit.columns K (Fin l.length) (k+m)))
  rw [ExplicitFlagAudit.columns_eq]
  exact (geometric_cell_finite K ((validInput_iff ..).mp h).2).1

omit [CharZero K] in
theorem image_iff (ys : List (ℕ × ℕ)) :
    Indexed (Image K k m l) ys ↔ Tower (geometricAction K (k+m) m (rows k l)) ys := by
  let a := rows k l
  change Indexed (fun p : Perm (ExplicitFlagAudit.PL m a
    (ExplicitFlagAudit.columns K (Fin l.length) (k+m))) =>
      ∃ g, ∀ X, ExplicitFlagAudit.actsP g X (p X)) ys ↔ _
  rw [ExplicitFlagAudit.columns_eq,← indexed_iff]
  suffices h : (fun p : Perm (ExplicitFlagAudit.PL m a
    (fun i => ⇑(geometricCell K (Fin l.length) (k+m) i))) =>
      ∃ g, ∀ X, ExplicitFlagAudit.actsP g X (p X)) =
      (fun p => ∃ g, geometricAction K (k+m) m a g = p) by rw [h]; exact Iff.rfl
  ext p
  refine exists_congr fun g => ?_
  simp only [ExplicitFlagAudit.vector_move K (k+m) m a]
  exact ⟨fun t => Equiv.ext t,fun h X => DFunLike.congr_fun h X⟩

theorem positive_iff (d : ℕ) (xs : List (ℕ × ℕ)) :
    classify k m l = .positive d xs ↔ Fits k m l ∧ 0 < d ∧
      Nat.card (Points K k m l) = d ∧ Indexed (Image K k m l) xs := by
  rw [classify_positive K,point_count,image_iff]
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,?_⟩
  rintro ⟨v,h,dg,g⟩
  exact ⟨v,h,dg,g,(incidence_tower_iff K ((validInput_iff ..).mp v).2).mpr g⟩

theorem correct : Correct classify Answer.invalid Answer.zero Answer.positive := by
  intro K _ _ k m l
  refine ⟨classify_failure ..,finite_points K k m l,?_,?_,positive_iff K k m l,?_⟩
  · change classify k m l = .zero ↔ Fits k m l ∧
      IsEmpty (ExplicitFlagAudit.PL m (rows k l) (ExplicitFlagAudit.columns K
        (Fin l.length) (k+m)))
    rw [ExplicitFlagAudit.columns_eq]
    exact classify_empty K k m l
  · rw [classify_one K,← point_count]
    refine and_congr Iff.rfl ?_
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · rintro ⟨sub,⟨x⟩⟩
      exact ⟨x,fun y => sub.elim y x⟩
    rintro ⟨x,hx⟩
    exact ⟨⟨fun u v => (hx u).trans (hx v).symm⟩,⟨x⟩⟩
  intro d xs h
  obtain ⟨eq,bounds⟩ := classify_parameters h
  refine ⟨eq,bounds,fun ys => ?_⟩
  rw [image_iff]
  exact (classify_unique K h ys).1

open AlgebraicGeometry CategoryTheory
open ExplicitFlagAudit (BaseProduct Lift IsIncidence actsL exchange scheme_move unmarked Gal)

private theorem pull {Ω Ψ G : Type} {r : G → Ω → Ω → Prop} {s : G → Ψ → Ψ → Prop}
    (e : Ω ≃ Ψ) (he : ∀ g x y, r g x y ↔ s g (e x) (e y))
    (t : Indexed (fun p => ∃ g, ∀ x, s g x (p x)) xs) :
    Indexed (fun p => ∃ g, ∀ x, r g x (p x)) xs := by
  cases t with
  | point one all =>
    obtain ⟨x,hx⟩ := one
    refine .point ⟨e.symm x,fun z => e.injective ?_⟩ (fun p => ?_)
    · rw [apply_symm_apply]
      exact hx _
    obtain ⟨g,hg⟩ := all (e.permCongr p)
    refine ⟨g,fun y => (he g y (p y)).mpr ?_⟩
    simpa only [permCongr_apply,symm_apply_apply] using hg (e y)
  | step old lo hi f image =>
    refine .step old lo hi (e.trans f) (fun p => ?_)
    have move : (∃ g, ∀ x, r g x (p x)) ↔ ∃ g, ∀ y, s g y (e.permCongr p y) := by
      refine exists_congr fun g => ?_
      constructor
      · intro h y
        obtain ⟨x,rfl⟩ := e.surjective y
        simpa only [permCongr_apply,symm_apply_apply] using (he g x (p x)).mp (h x)
      intro h x
      exact (he g x (p x)).mpr (by
        simpa only [permCongr_apply,symm_apply_apply] using h (e x))
    refine move.trans ((image (e.permCongr p)).trans ?_)
    constructor
    · rintro ⟨δ,hδ,σ,hσ⟩
      refine ⟨δ,hδ,σ,fun x => ?_⟩
      simpa only [permCongr_apply,symm_apply_apply,trans_apply] using hσ (e x)
    rintro ⟨δ,hδ,σ,hσ⟩
    refine ⟨δ,hδ,σ,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [permCongr_apply,symm_apply_apply,trans_apply] using hσ x

private theorem transport {Ω Ψ G : Type} {r : G → Ω → Ω → Prop} {s : G → Ψ → Ψ → Prop}
    (e : Ω ≃ Ψ) (he : ∀ g x y, r g x y ↔ s g (e x) (e y)) :
    Indexed (fun p => ∃ g, ∀ x, r g x (p x)) xs ↔
      Indexed (fun p => ∃ g, ∀ y, s g y (p y)) xs := by
  refine ⟨pull e.symm ?_,pull e he⟩
  intro g x y
  simpa only [apply_symm_apply] using (he g (e.symm x) (e.symm y)).symm

/-- For every presentation checked by minors on all affine test rings,
the same list describes exactly the permutations on the geometric lifts.
The first clause ensures the universal assertion is nonvacuous. -/
theorem incidence (v : Fits k m l) :
    (∃ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i) ∧
    ∀ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m),
      IsIncidence (padded k l) i →
      Finite (Lift i) ∧ Nat.card (Lift i) = Nat.card (Points K k m l) ∧
      (classify k m l = .zero ↔ IsEmpty (Lift i)) ∧
      (∀ d xs, classify k m l = .positive d xs ↔ 0 < d ∧ Nat.card (Lift i) = d ∧
        Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) xs) := by
  let a := rows k l
  have s := ((validInput_iff ..).mp v).2
  have hj := unmarked K (k+m) m a
  refine ⟨⟨_,_,hj⟩,fun Z i hi => ?_⟩
  obtain ⟨e,_,he⟩ := exchange hi hj
  let f := e.trans (fieldLifts (generic_rows K (k+m) m a) rfl)
  have fin := f.finite_iff.mpr (geometric_cell_finite K s).1
  have count : Nat.card (Lift i) = genericDegree K (k+m) m a := Nat.card_congr f
  refine ⟨fin,count.trans (point_count K k m l).symm,?_,fun d xs => ?_⟩
  · rw [classify_zero K,and_iff_right (show ValidInput k m l from v),← count]
    exact ⟨fun h => (Nat.card_eq_zero.mp h).resolve_right (fun t => t.not_finite fin),
      fun h => Nat.card_eq_zero.mpr (.inl h)⟩
  rw [positive_iff K,and_iff_right v,point_count,count,image_iff,← incidence_tower_iff K s,
    ← indexed_iff,transport e he]
  have eq : (fun p => ∃ g, incidenceAction K (k+m) m a g = p) =
      (fun p => ∃ g, ∀ x, actsL g x (p x)) := by
    ext p
    refine exists_congr fun g => ?_
    exact ⟨fun h x => (scheme_move K (k+m) m a g x (p x)).mpr (DFunLike.congr_fun h x),
      fun t => Equiv.ext fun x => (scheme_move K (k+m) m a g x (p x)).mp (t x)⟩
  rw [eq]
  exact Iff.rfl

/-- The level order is forced even if only the action on incidence lifts
is retained, in any presentation. -/
theorem incidence_unique {d : ℕ}
    (h : classify k m l = .positive d xs)
    {Z : Scheme.{0}} (i : Z ⟶ BaseProduct K (Fin l.length) (k+m) m)
    (hi : IsIncidence (padded k l) i) (ys : List (ℕ × ℕ)) :
    Indexed (fun p : Perm (Lift i) => ∃ g, ∀ x, actsL g x (p x)) ys ↔ ys = xs := by
  have v := ((positive_iff K k m l d xs).mp h).1
  obtain ⟨_,_,_,p⟩ := (incidence K k m l v).2 Z i hi
  obtain ⟨hd,hc,hx⟩ := (p d xs).mp h
  constructor
  · intro hy
    exact (Answer.positive.inj ( ((p d ys).mpr ⟨hd,hc,hy⟩).symm.trans h)).2
  rintro rfl
  exact hx

#check correct
#check incidence
#check incidence_unique
#print axioms correct
#print axioms incidence
#print axioms incidence_unique

end OrdinarySchubert.Partitions
