module

public import ThreeGlobal.ExchangeLRTangentSmooth
public import ThreeGlobal.ExchangeLRTangentRecover

/-! Passing between actual coupled representatives and simultaneous solutions. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag Filter
open scoped Topology

variable {ι κ : Type} {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {S : κ → Fin k → Fin n} {F : ι → Mat n n} {G : κ → Mat n n} {X Y : Mat n k} {t : ℂ}

def extract (P : Fin k → Fin n) (R : ι → Fin k → Fin n) (S : κ → Fin k → Fin n)
    (F : ι → Mat n n) (G : κ → Mat n n) (X Y : Mat n k) : Pair P R S :=
  (recover .upper P R F X,recover .lower P S G Y)

theorem represented (h : Joined P R S F G t X Y) :
    left t (extract P R S F G X Y) = X ∧ right t (extract P R S F G X Y) = Y :=
  reconstruct h.1 h.2.1 h.2.2.1 _ rfl rfl

theorem system_of_joined (hu : ∀ i, IsUnit (F i).det) (hv : ∀ i, IsUnit (G i).det)
    (h : Joined P R S F G t X Y) : system P R S F G (t,extract P R S F G X Y) = 0 := by
  obtain ⟨a,b⟩ := represented h
  obtain ⟨hx,hy,_,⟨W,Z,hz,sol⟩,⟨W',Z',hz',sol'⟩⟩ := h
  simp only [system,a,b]
  rw [extract,recover_eq .upper hu hx hz sol,recover_eq .lower hv hy hz' sol']
  exact Prod.ext (residual_record .upper P hz sol) (residual_record .lower P hz' sol')

theorem joined_of_system (hp : StrictMono P)
    (hr : ∀ i, StrictMono (R i)) (hs : ∀ i, StrictMono (S i))
    {w : Pair P R S} (eq : system P R S F G (t,w) = 0) :
    Joined P R S F G t (left t w) (right t w) := by
  obtain ⟨x,y,c⟩ := normalized hp t w
  exact ⟨x,y,c,fits_of_residual (v := w.1) hr (congrArg Prod.fst eq),
    fits_of_residual (v := w.2) hs (congrArg Prod.snd eq)⟩

theorem tendsto_extract (hu : ∀ i, IsUnit (F i).det) (hv : ∀ i, IsUnit (G i).det)
    (h : Joined P R S F G t X Y) :
    Tendsto (fun z : ℂ × Mat n k × Mat n k =>
        (z.1,extract P R S F G z.2.1 z.2.2)) (𝓝 (t,X,Y)) (𝓝 (t,extract P R S F G X Y)) := by
  have ca := continuousAt_recover .upper hu h.1 h.2.2.2.1
  have cb := continuousAt_recover .lower hv h.2.1 h.2.2.2.2
  have a : ContinuousAt (fun z : ℂ × Mat n k × Mat n k => recover .upper P R F z.2.1)
      (t,X,Y) := ca.comp (x := (t,X,Y)) (f := fun z : ℂ × Mat n k × Mat n k => z.2.1)
    continuous_snd.fst.continuousAt
  have b : ContinuousAt (fun z : ℂ × Mat n k × Mat n k => recover .lower P S G z.2.2)
      (t,X,Y) := cb.comp (x := (t,X,Y)) (f := fun z : ℂ × Mat n k × Mat n k => z.2.2)
    continuous_snd.snd.continuousAt
  exact continuousAt_fst.prodMk (a.prodMk b)

end ThreePlane.Compute.LR.Tangent
