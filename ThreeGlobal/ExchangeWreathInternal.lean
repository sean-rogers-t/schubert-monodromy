module

public import ThreeGlobal.ExchangeWreathMatchedSeed

/-!
# Excluding a generator moving a clique inside its class

An internal movement must preserve the common label by specialization
of equal colors. Its displacement is then a matching displacement.
The exclusion of a two-cycle of rank dependencies gives a contradiction.
The rank-dependence statements are geometric inputs.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G I Ω Y D C : Type} [Group G] [LinearOrder D]
  {π : G →* Perm Ω} {q : G →* Perm I} {e : Ω ≃ I × Y} {B : Setoid I}
  {d : Ω → Ω → D} {f : Ω → I} {color : Ω → C} {g : G} {b : D}

/-- Within a clique distances are constant off the diagonal and strictly
less than distances between cliques. -/
structure CliqueDistance (f : Ω → I) (d : Ω → Ω → D) (b : D) : Prop where
  within : ∀ x y, x ≠ y → f x = f y → d x y = b
  across : ∀ x y, f x ≠ f y → b < d x y

/-- Abstract dependencies needed for the contradiction. A point and its
image under p determine the first rank in the shorter-comparison rule. -/
structure RankRules (p : Perm Ω) (d : Ω → Ω → D) (b : D)
    (color : Ω → C) (depends : D → D → Prop) : Prop where
  equal : ∀ x y, x ≠ y → color x = color y → depends b (d x y)
  shorter : ∀ x y, p x ≠ x → p y ≠ y → x ≠ y → p x ≠ y →
    d x y = b → d x y < d x (p y) → depends (d x (p x)) b
  noCycle : ∀ v, depends b v → depends v b → False

theorem Colors.internal_label (c : Colors π e B color)
    (dist : CliqueDistance (fun x => (e x).1) d b)
    (proj : ∀ x, (e (π g x)).1 = q g (e x).1)
    (inv : Function.Involutive (π g)) (short : ShorterRule (π g) d color)
    {i : I} (rel : B.r i (q g i)) (ne : q g i ≠ i) (a : Y) :
    π g (e.symm (i,a)) = e.symm (q g i,a) := by
  let x := e.symm (i,a)
  let y := e.symm (q g i,a)
  have hx : (e x).1 = i := congrArg Prod.fst (e.apply_symm_apply _)
  have hy : (e y).1 = q g i := congrArg Prod.fst (e.apply_symm_apply _)
  have issued : (e (π g x)).1 = q g i := by rw [proj,hx]
  have back : (e (π g y)).1 = i := by
    rw [proj,hy,← issued,← proj,inv,hx]
  have cross : (e x).1 ≠ (e y).1 := by rw [hx,hy]; exact ne.symm
  have mx : π g x ≠ x := fun h => ne (by rw [← issued,h,hx])
  have my : π g y ≠ y := fun h => ne (by rw [← hy,← h,back])
  by_contra diff
  have notsame : x ≠ π g y := fun h => diff (show π g x = y by rw [h,inv])
  have less : d x (π g y) < d x y := by
    rw [dist.within x (π g y) notsame (hx.trans back.symm)]
    exact dist.across _ _ cross
  have eq := short x y mx my (fun h => cross (congrArg (fun z => (e z).1) h))
    diff (c.matching i _ rel a) less
  have read : e.symm (i,(e (π g y)).2) = π g y :=
    e.symm_apply_eq.mpr (Prod.ext back.symm rfl)
  have hc : a = (e (π g y)).2 := c.separate i (by
    change color x = color (e.symm (i,(e (π g y)).2))
    rw [read]
    exact eq)
  exact notsame ((congrArg (fun z => e.symm (i,z)) hc).trans read)

theorem Colors.no_internal [Nontrivial Y] (c : Colors π e B color)
    (dist : CliqueDistance (fun x => (e x).1) d b)
    (proj : ∀ x, (e (π g x)).1 = q g (e x).1)
    (inv : Function.Involutive (π g)) (short : ShorterRule (π g) d color)
    {depends : D → D → Prop} (rules : RankRules (π g) d b color depends)
    (i : I) (rel : B.r i (q g i)) : q g i = i := by
  by_contra ne
  obtain ⟨x,y,xy⟩ := exists_pair_ne Y
  have at_label := c.internal_label dist proj inv short rel ne
  have apart (a v : Y) : e.symm (q g i,a) ≠ e.symm (i,v) :=
    fun h => ne (Prod.mk.inj (e.symm.injective h)).1
  have moved (a : Y) : π g (e.symm (i,a)) ≠ e.symm (i,a) := by
    rw [at_label]
    exact apart a a
  have diff : e.symm (i,x) ≠ e.symm (i,y) := fun h => xy (Prod.mk.inj (e.symm.injective h)).2
  have near := dist.within _ _ diff (by rw [e.apply_symm_apply,e.apply_symm_apply])
  have far := dist.across (e.symm (i,x)) (e.symm (q g i,y))
    (by rw [e.apply_symm_apply,e.apply_symm_apply]; exact Ne.symm ne)
  have left := rules.equal _ _ (moved x).symm
    (by rw [at_label]; exact c.matching i _ rel x)
  have right := rules.shorter _ _ (moved x) (moved y) diff
    (by rw [at_label]; exact apart x y) near (by rwa [near,at_label])
  exact rules.noCycle _ left right

end ThreePlane.Exchange.Wreath
