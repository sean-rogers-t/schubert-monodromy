module

public import ThreeGlobal.BranchBendData
public import ThreeGlobal.BranchMixTransport
public import ThreeGlobal.BranchMixSigns

/-!
# Unequal generic intersection profiles force a rank-preserving branch
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

namespace Branch.Duo
open Bend

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}
    {r t : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}
    {f : fixing K ar} {j : R →ₐ[K] L} {ρ : R →ₐ[K] E}
    {X : Fiber ar r} {Y : Fiber ar t}


variable [CharZero K] [Fintype ι] [IsAlgClosed E] [IsLocalHom ρ]

/-- On a nonflat branch the whole vector of lost ranks is the rank of
a single nonzero special morphism. This uses neither same-dimensional
charts nor a rank assertion just for the leading coefficient. -/
theorem loss_rank (d : Duo f j ρ X) (e : Duo f j ρ Y)
    (q : Problem K ar r) (p : Problem K ar t)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    (h : preserved a d.special) (k : preserved a e.special) (loss : ¬ Flat d e) :
    ∃ Z : Changes ι n E, (∀ b, deltaAt a Z b ∈
      stable ((d.special ⊓ e.special) (armSource b)) ((d.special ⊔ e.special) (armTarget b))) ∧
      Z ∉ linearSystem (d.special ⊓ e.special) (d.special ⊔ e.special) ∧
      relativeRank d.special e.special Z = rk (X.val ⊔ Y.val) - rk (d.special ⊔ e.special) := by
  obtain ⟨b,w,P,Q,Z,eg,es,dep,hp,hq,ph,pt,rp,rq,sp,sq,ty,rank⟩ :=
    d.straighten e q p x ex ey h k loss
  obtain ⟨l,le,hP,hQ⟩ := mix_transport q p X Y j hj ρ i w eg es dep ht P Q hp hq ph pt rp rq
  have ha : (fun u => (b u).map l.toRingHom) = a := by
    have c := entries_map b l.toRingHom
    have m := congrArg unpack (c.trans le)
    rwa [unpack_entries,unpack_entries] at m
  have eu : extendPacket l (imageAt P j) = d.special := (funext hP).trans sp
  have ev : extendPacket l (imageAt Q j) = e.special := (funext hQ).trans sq
  have m := mixed_map l ty
  have r := (relativeRank_map l (imageAt P j) (imageAt Q j) Z).trans rank
  rw [ha,eu,ev] at m
  rw [eu,ev] at r
  exact ⟨_,m,fun z => loss (sub_eq_zero.mp (r.symm.trans (relative_zero z))),r⟩

end Branch.Duo

open Branch
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r t : VectorZ ι n}
    [Fintype ι] [CharZero K] [IsAlgClosed L]

/-- The two orientations cannot both lose rank if they have different
sum dimensions. The two losses would be measured by nonzero elements of
one and the same line. -/
theorem Problem.mixed_flat (q : Problem K ar r) (p : Problem K ar t) : MixedFlat K ar r t := by
  intro E R _ _ _ _ _ _ f j ρ _ X Y d e hj _ i x ex a ey ht iv _ mx my ne
  obtain ⟨bh,ch,_⟩ := d.fold q mx hj i x ex ey ht
  obtain ⟨bt,ct,ft⟩ := e.fold p my hj i x ex ey ht
  by_contra! bad
  obtain ⟨U,tu,nu,ru⟩ := d.loss_rank e q p hj i x ex ey ht bh.keep bt.keep bad.1
  obtain ⟨V,tv,nv,rv⟩ := (d.rev iv).loss_rank e q p hj i x ex ey ht
    (by rw [Duo.rev_special]; exact bh.keep) bt.keep bad.2
  rw [Duo.rev_special] at tv nv rv
  have rank := mixed_rank ht bh bt ch ct ft tu tv nu nv
  rw [ru,rv,sub_left_inj] at rank
  exact ne rank

end ThreePlane.Exchange
