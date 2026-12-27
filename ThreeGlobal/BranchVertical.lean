module

public import ThreeGlobal.BranchConsequences
public import ThreeGlobal.BranchClique

/-!
# From vertical inertia to recursive monodromy

The quotient exhibiting a complete component as a fiber need not
satisfy the Euler table for the two cuts. Replace it by a quotient
which does. The two quotient maps identify exactly the same pairs,
so inertia inside a fiber of the second also acts inside a fiber of
the first.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile Wreath

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r b t : VectorZ ι n} {f : Fiber ar r → Fiber ar t}

/-- Stabilizer motion with the indicated incidence dimensions can
already be witnessed by affine divisorial inertia. -/
def VerticalExists (K : Type) [Field K] [Algebra K L] [Fintype ι]
    (ar : ι → Arrows n L) : Prop :=
  ∀ {r t : VectorZ ι n}, Problem K ar r → Problem K ar t →
    ∀ (P : Fiber ar r) (T : Fiber ar t), CliqueEuler r t (rk (P.val ⊓ T.val)) →
      ∀ g : fixing K ar, action K ar t g T = T → action K ar r g P ≠ P →
        ∃ h ∈ arrowInertia K ar, action K ar t h T = T ∧ action K ar r h P ≠ P

variable [Fintype ι]

theorem CliqueMap.complete (c : CliqueMap K ar r b t f) (P : Fiber ar r) :
    ¬ Missing b P := by
  rintro ⟨U,V,ne,bad⟩
  have p : Path b U.val V.val := (path_symm U.property).trans V.property
  have eq := (c.cliques.components _ _).mpr p
  exact bad (((c.cliques _ _).mp eq).resolve_left fun e => ne (Subtype.ext e))

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L]

/-- For every ordered nearest edge there is an inertia element
fixing its component and moving the initial vertex. -/
theorem VerticalExists.in_clique (v : VerticalExists K ar) (q : Problem K ar r)
    (m : Minimum ar r b) (c : CliqueMap K ar r b t f)
    {P Q : Fiber ar r} (e : Edge b P Q) :
    ∃ h ∈ arrowInertia K ar, action K ar t h (f P) = f P ∧
      action K ar r h P ≠ P ∧ Edge b P (action K ar r h P) := by
  obtain ⟨u,d,k,table⟩ := q.complete_drop_euler m (c.complete P)
  obtain ⟨g,hg⟩ := q.orbit P Q
  have same : action K ar u g (d P) = d P :=
    (k.equivariant g P).symm.trans ((congrArg d hg).trans ((k.cliques P Q).mpr (.inr e)).symm)
  obtain ⟨h,hh,fix,move⟩ := v q k.target P (d P) (table P) g same
    (fun he => m.ne e (he.symm.trans hg))
  have edge := ((k.cliques P _).mp ((k.equivariant h P).trans fix).symm).resolve_left
    (Ne.symm move)
  exact ⟨h,hh,(c.equivariant h P).symm.trans ((c.cliques P _).mpr (.inr edge)).symm,
    move,edge⟩

theorem VerticalExists.no_horizontal (v : VerticalExists K ar) (d : ℕ) :
    ¬ HorizontalObstruction K ar d := by
  rintro ⟨r,b,q,_,m,_,t,f,c,_,_,_,fixed⟩
  obtain ⟨P,Q,e⟩ := m.attains
  obtain ⟨h,hh,fix,move,_⟩ := v.in_clique q m c e
  exact move (fixed h hh P fix)

theorem VerticalExists.signed (v : VerticalExists K ar) : SignedCliques K ar := by
  intro r b q m t f c
  obtain ⟨P,Q,e⟩ := m.attains
  obtain ⟨h,hh,_,move,edge⟩ := v.in_clique q m c e
  exact ⟨h,P,c.signed_of_inertia q m hh edge,move⟩

/-- Every nonempty balanced fiber on these arrows is recursive. -/
theorem Problem.recursive_of_vertical (q : Problem K ar r) (v : VerticalExists K ar)
    (pos : 0 < Nat.card (Fiber ar r)) : Recursive (action K ar r) := by
  by_contra bad
  exact v.no_horizontal _ (q.obstruction pos true bad).horizontal

theorem Problem.full_iff_chain_of_vertical (q : Problem K ar r) (v : VerticalExists K ar)
    (pos : 0 < Nat.card (Fiber ar r)) :
    Full (action K ar r) ↔ Wreath.Chain (action K ar r) :=
  q.full_iff_chain v.signed pos

end ThreePlane.Exchange
