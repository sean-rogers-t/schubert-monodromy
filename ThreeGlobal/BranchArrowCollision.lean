module

public import ThreeGlobal.BranchArrowPolynomial

/-!
# At most two sheets reduce to any one graph in a balanced packet chart
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover MvPolynomial

variable {K L R E ι : Type} [Field K] [Field L] [CommRing R] [Field E]
  [Algebra K L] [Algebra K R] [Algebra K E] [IsDomain R] [IsLocalRing R]
  {n : ℕ} {ar : ι → Arrows n L} {r : VectorZ ι n}
  [IsAlgClosed L] [CharZero K] [Fintype ι]

namespace PacketChart

variable (g : PacketChart K r)

private theorem collision_data (q : Problem K ar r)
    (f : R →ₐ[K] L) (hf : Function.Injective f) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (x : Entry ι n → R) (hx : f ∘ x = entries ar)
    (ht : (entryIdeal K (ρ ∘ x)).height = 1)
    (y : Fin 3 → g.Slot → R) (hy : ∀ i, ρ ∘ y i = ρ ∘ y 0)
    (U : Fin 3 → g.Graphs L) (hu : ∀ i, f ∘ y i = g.parameters (U i) ar)
    (hp : ∀ i, preserved ar (g.packet (U i))) (hr : ∀ i, rk (g.packet (U i)) = r) :
    ¬Function.Injective (fun i => g.packet (U i)) := by
  intro hinj
  have hc : Nat.card g.Slot = Nat.card (Entry ι n) := by
    have h := g.card_slot ((rk_nonneg _).trans_eq (hr 0))
    rw [q.zero, add_zero] at h
    exact Int.ofNat_injective h
  have ha (i) : aeval (y i) ∘ g.polyRecover = x := by
    funext k
    apply hf
    have e := DFunLike.congr_fun (comp_aeval (y i) f) (g.polyRecover k)
    have e' := g.polyRecover_eval (f ∘ y i)
    have e' := e'.trans (by rw [hu, g.recover_parameters (hp i)] : g.recover (f ∘ y i) = entries ar)
    exact e.trans ((congrFun e' k).trans (congrFun hx k).symm)
  have ht' : aeval (ρ ∘ y 0) ∘ g.polyRecover = ρ ∘ x := by
    funext k
    exact (DFunLike.congr_fun (comp_aeval (y 0) ρ).symm (g.polyRecover k)).trans
      (congrArg ρ (congrFun (ha 0) k))
  have e := Branch.three_lifts_of_dependent ρ y _ hy g.polyRecover hc
    (fun i j k => congrFun ((ha i).trans (ha j).symm) k)
    (ht'.symm ▸ ht) (fun i j => g.mixedTuple (y i) (y j))
    (fun i j => g.mixed_switch _ _) (by
      intro i j ne h
      have h' := h.map (f := f) hf.injOn
      rw [g.mixed_map, hu, hu] at h'
      exact g.mixed_dependent q _ _ (hp i) (hp j) (hr i) (hr j) (hinj.ne ne) h')
  have eq := (hu 0).symm.trans ((congrArg (fun z => f ∘ z) (e 0 1)).trans (hu 1))
  have eg := congrArg (fun z => g.packet (g.graphs z)) eq
  exact (by decide : (0 : Fin 3) ≠ 1) (hinj eg)

/-- In a chart integral at the given place, three distinct packets
cannot have the same graph after reduction. -/
theorem no_triple (q : Problem K ar r) (f : R →ₐ[K] L) (hf : Function.Injective f)
    (ρ : R →ₐ[K] E) [IsLocalHom ρ] (x : Entry ι n → R) (hx : f ∘ x = entries ar)
    (ht : (entryIdeal K (ρ ∘ x)).height = 1)
    (V : Fin 3 → g.Graphs R)
    (hv : ∀ i v, (V i v).map ρ = (V 0 v).map ρ)
    (Y : Fin 3 → Fiber ar r)
    (hy : ∀ i, g.packet (fun v => (V i v).map f) = (Y i).val) :
    ¬Function.Injective Y := by
  let U (i) : g.Graphs L := fun v => (V i v).map f
  let y (i) := g.ringParameters (V i) x
  have e (i) : ρ ∘ y i = ρ ∘ y 0 := by
    have he : ρ ∘ x = entries (unpack (ρ ∘ x)) := (entries_unpack _).symm
    unfold y
    rw [g.ringParameters_map _ _ ρ he, g.ringParameters_map _ _ ρ he,
      show (fun v => (V i v).map ρ) = (fun v => (V 0 v).map ρ) from funext (hv i)]
  intro h
  apply g.collision_data q f hf ρ x hx ht y e U (fun i => g.ringParameters_map _ _ f hx)
  · intro i
    rw [show g.packet (U i) = _ from hy i]
    exact (Y i).property.1
  · intro i
    rw [show g.packet (U i) = _ from hy i]
    exact (Y i).property.2
  intro i j e
  exact h (Subtype.ext ((hy i).symm.trans (e.trans (hy j))))

end PacketChart

end ThreePlane.Exchange
