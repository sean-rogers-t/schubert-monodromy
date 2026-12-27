module

public import ThreeGlobal.RankObstructionNewChosen

/-!
# Detected factors have no constant forms

Rigidity kills all diagonal motions of a block. General representatives
of any two simple intervals of equal dimensions are conjugate over the
base field. Thus a constant form for either one excludes detection on
the other.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

variable {W Z : Family a L} {X Y : VertexMaps a a L}

namespace Piece

variable (g : Piece M B A A P)

theorem lower_of_zero {v z} (l : z ∈ B v) (h : g.q v *ᵥ z = 0) : z ∈ A v := by
  simpa only [h, mulVec_zero, sub_zero] using g.rest v z l

def liftChange (V : VertexMaps b b L) : VertexMaps a a L :=
  fun v => g.i v * V v * g.q v

theorem localized (V : VertexMaps b b L) : Localizes A B (g.liftChange V) := by
  constructor
  · intro v x hx
    rw [liftChange,← mulVec_mulVec,g.kills_lower _ _ hx,mulVec_zero]
  intro v x
  rw [liftChange,← mulVec_mulVec,← mulVec_mulVec]
  exact g.land _ _

theorem compress (V : VertexMaps b b L) (u : Window A B W)
    (eq : delta P P V = fun e => g.q (armTarget e) * W e * g.i (armSource e))
    (e x) (hx : x ∈ B (armSource e)) :
    g.q (armTarget e) *ᵥ ((W - delta M M (g.liftChange V)) e *ᵥ x) = 0 := by
  have y := congrArg (fun Z => Z *ᵥ (g.q (armSource e) *ᵥ x)) (congrFun eq e)
  rw [delta_apply,sub_mulVec] at y
  have a := u.1 e _ (g.rest _ _ hx)
  rw [mulVec_sub,sub_eq_zero] at a
  have p := g.proj e _ (Submodule.mem_sup_left hx)
  have k := g.proj e _ (Submodule.mem_sup_left (g.land _ (V _ *ᵥ (g.q _ *ᵥ x))))
  simp only [← mulVec_mulVec,← a] at y
  rw [Pi.sub_apply,delta_apply,sub_mulVec,mulVec_sub,sub_eq_zero]
  simp only [sub_mulVec,mulVec_sub,← mulVec_mulVec,liftChange,g.back,p,k]
  rw [g.back] at k
  simpa only [g.back] using y.symm

include g in
theorem silent (d : Gradient w M) (u : Cut w M A) (v : Cut w M B) (ab : A ≤ B)
    (hr : Rigid P) (win : Window A B W) : d.test W = 0 := by
  obtain ⟨V,eq⟩ := hr (fun e => g.q (armTarget e) * W e * g.i (armSource e))
  have t := win.sub ((g.localized V).orbit u.keep v.keep)
  have z := d.kills ab u v t
    (fun e x hx => g.lower_of_zero (t.2 e x) (g.compress V win eq e x hx))
  rwa [map_sub,d.orbit,sub_zero] at z

end Piece

theorem Gradient.moving [Fintype ι] [IsAlgClosed L] [CharZero K] (d : Gradient w M)
    (big : Cardinal.aleph0 ≤ Algebra.trdeg K L) (hi : AlgebraicIndependent K (values M))
    (m : Semistable w M) : (d.support hi m).Moving K := by
  intro U V s mark static
  obtain ⟨A,B,t,⟨W,w,nw⟩,r⟩ := mark
  obtain ⟨a,P,hp,⟨g⟩⟩ := s.general_piece big hi m
  obtain ⟨b,Q,hq,⟨f⟩⟩ := t.general_piece big hi m
  have rg := g.represents.rank s.lt.le
  have rf := f.represents.rank t.lt.le
  have eq : b = a := funext fun i =>
    Nat.cast_injective (R := ℤ) (congrFun (rf.symm.trans (r.trans rg)) i)
  subst b
  have k := rigid_general_constant hp (g.defined s.lt.le static)
  obtain ⟨σ,e⟩ := match_families hp hq
  have q : Rigid Q := e ▸ (show Rigid (twist σ P) from twist_surj k σ)
  exact nw (f.silent d t.low t.high t.lt.le q w)

end ThreePlane.Exchange.Obstruction
