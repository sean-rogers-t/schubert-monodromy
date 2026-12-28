module

public import ThreeGlobal.ExchangeLRDPBase

/-! Every retained prefix is realized by its stored sequence of choices. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
variable {s t : ℕ} {menu : Menu ι n k m s t} {l : List ι} {S : State ι n k m s t}
  [DecidableEq ι] {f : Trans k m} {g : Trans s t}

theorem map_update {i : ι} (a : Ticket n k m s t) (ni : i ∉ l)
    {B : Type} (h : Ticket n k m s t → B) (u : ι → Ticket n k m s t) :
    ((i :: l).map fun j => h (Function.update u i a j)) = h a :: (l.map fun j => h (u j)) := by
  rw [List.map_cons,Function.update_self]
  congr 1
  exact List.map_congr_left fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun e => ni (e ▸ hj))]

theorem sound (hf : Exact f) (hg : Exact g) (nd : l.Nodup) (h : S ∈ compute f g menu l) :
    Reach menu l S := by
  induction l generalizing S with
  | nil =>
    have e := List.mem_singleton.mp h
    subst S
    exact initial_ok menu
  | cons i l ih =>
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    change S ∈ extend f g menu i (compute f g menu l) at h
    obtain ⟨a,ha,x⟩ := List.mem_flatMap.mp (kept h)
    obtain ⟨p,hp,z⟩ := List.mem_flatMap.mp x
    obtain ⟨u,hu,x⟩ := List.mem_flatMap.mp z
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp x
    have r := ih nl hp
    constructor
    · intro j hj
      change Function.update p.use i a j ∈ _
      rcases List.mem_cons.mp hj with e|e
      · subst j
        rwa [Function.update_self]
      rw [Function.update_of_ne (show j ≠ i from fun w => ni (w ▸ e))]
      exact r.valid _ e
    · simp only [insert,map_update a ni Ticket.left]
      exact (hf _ _ _).mpr ⟨_,r.left,hu⟩
    · simp only [insert,map_update a ni Ticket.right]
      exact (hg _ _ _).mpr ⟨_,r.right,hv⟩
    · simp only [insert,map_update a ni Ticket.score,List.sum_cons,r.score]
    · simp only [insert,map_update a ni Ticket.value,List.sum_cons,r.value]

end ThreePlane.Compute.LR.DP
