module

public import ThreeGlobal.ExchangeLRTangentInverse
public import ThreeGlobal.ExchangeLRTangentCompare
public import ThreeGlobal.ExchangeLRDiagGraph

/-!
# Local continuation from opposite cells

Each pair of independent-flag solutions in compatible upper and lower
cells, with the two expected dimensions, continues locally to one
coupled pair. Uniqueness is stated in the two normalized matrices alone.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag Filter
open scoped Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n k : ℕ} {P : Fin k → Fin n}
  {R : ι → Fin k → Fin n} {S : κ → Fin k → Fin n}
  {F : ι → Mat n n} {G : κ → Mat n n} {X Y : Mat n k}

theorem coupled_branch (hp : StrictMono P)
    (hr : ∀ i, StrictMono (R i)) (hs : ∀ i, StrictMono (S i))
    (hF : Free F) (hG : Free G)
    (hu : ∀ i, IsUnit (F i).det) (hv : ∀ i, IsUnit (G i).det)
    (e : (∑ i, codim (R i)) = dim .upper P) (e' : (∑ i, codim (S i)) = dim .lower P)
    (hx : Upper P X) (hy : Lower P Y) (fitX : Fits R F X) (fitY : Fits S G Y) :
    ∃ f g : ℂ → Mat n k, f 0 = X ∧ g 0 = Y ∧ ContinuousAt f 0 ∧ ContinuousAt g 0 ∧
      (∀ᶠ t in 𝓝 0, Joined P R S F G t (f t) (g t)) ∧
      ∀ᶠ z in 𝓝 ((0:ℂ),X,Y), Joined P R S F G z.1 z.2.1 z.2.2 →
        z.2.1 = f z.1 ∧ z.2.2 = g z.1 := by
  have init : Joined P R S F G 0 X Y :=
    ⟨hx.1,hy.1,(zero_iff hx.1 hy.1).mpr ⟨hx,hy⟩,fitX,fitY⟩
  obtain ⟨w,base,cont,sol,uniq⟩ := inverse hp hr hs hF hG e e' (system_of_joined hu hv init)
  have c : ContinuousAt (fun t : ℂ => (t,w t)) 0 := continuousAt_id.prodMk cont
  refine ⟨fun t => left t (w t),fun t => right t (w t),?_,?_,
    (continuous_left (P:=P) (R:=R) (S:=S)).continuousAt.comp (x := (0:ℂ))
      (f := fun t : ℂ => (t,w t)) c,
    (continuous_right (P:=P) (R:=R) (S:=S)).continuousAt.comp (x := (0:ℂ))
      (f := fun t : ℂ => (t,w t)) c,?_,?_⟩
  · exact (congrArg (left 0) base).trans (represented init).1
  · exact (congrArg (right 0) base).trans (represented init).2
  · exact sol.mono fun _ ht => joined_of_system hp hr hs ht
  filter_upwards [(tendsto_extract hu hv init).eventually uniq] with z hz a
  have hw : extract P R S F G z.2.1 z.2.2 = w z.1 := hz (system_of_joined hu hv a)
  rw [← hw]
  exact ⟨(represented a).1.symm,(represented a).2.symm⟩

end ThreePlane.Compute.LR.Tangent
