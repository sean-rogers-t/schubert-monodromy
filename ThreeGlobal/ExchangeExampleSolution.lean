module

public import ThreeGlobal.ExchangeExampleDiagonal
import Mathlib.Tactic.FinCases

/-!
# All solutions for the four middle planes

The first two incidence bounds force a direct sum. The third forces
the two summands to agree in the common coordinates, and the fourth
forces invariance under the diagonal operator.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Module Matrix ThreePlane.Frame

variable {N j : ℕ} {L : Type} [Field L] {A B : Cols N L} {d : Vec N L}
    {H : Space N L} {U V : Sub N L} {g : Fin 4 → Frame L (Fin (N+N))}

def paired (A B : Cols N L) (U V : Sub N L) : Space N L :=
  U.map A.mulVecLin ⊔ V.map B.mulVecLin

def plane (A B : Cols N L) (s : Finset (Fin N)) : Space N L :=
  paired A B (axes L s) (axes L s)

theorem Joint.mem (h : Joint A B) (U V : Sub N L) (x y : Vec N L) :
    A *ᵥ x + B *ᵥ y ∈ paired A B U V ↔ x ∈ U ∧ y ∈ V := by
  rw [paired,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,e⟩
    obtain ⟨rfl,rfl⟩ := h.unique e
    exact ⟨hu,hv⟩
  exact fun ⟨hx,hy⟩ => ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩

theorem Joint.plane_le (h : Joint A B) {s t : Finset (Fin N)} :
    plane A B s ≤ plane A B t ↔ s ⊆ t := by
  constructor
  · intro he
    apply (axes_le (L := L)).mp
    intro x hx
    exact ((h.mem _ _ x 0).mp (he ((h.mem _ _ x 0).mpr ⟨hx,Submodule.zero_mem _⟩))).1
  intro he
  have ha := (axes_le (L := L)).mpr he
  exact sup_le_sup (Submodule.map_mono ha) (Submodule.map_mono ha)

theorem Joint.paired_dim (h : Joint A B) (U V : Sub N L) :
    finrank L (paired A B U V) = finrank L U + finrank L V := by
  have hd : Disjoint (U.map A.mulVecLin) (V.map B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
    have ee : A *ᵥ x + B *ᵥ 0 = A *ᵥ 0 + B *ᵥ y := by
      rw [mulVec_zero, mulVec_zero,add_zero,zero_add]
      exact e.symm
    rw [(h.unique ee).1,map_zero]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (U.map A.mulVecLin) (V.map B.mulVecLin)
  rw [hd.eq_bot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective _ h.first U).finrank_eq,
    ← (Submodule.equivMapOfInjective _ h.second V).finrank_eq] at e
  exact e

def part (H : Space N L) (A : Cols N L) : Sub N L := H.comap A.mulVecLin

theorem part_dim (H : Space N L) (inj : Function.Injective A.mulVecLin) :
    finrank L (part H A) = finrank L ↥(H ⊓ A.mulVecLin.range) := by
  rw [(Submodule.equivMapOfInjective _ inj (part H A)).finrank_eq,part,
    Submodule.map_comap_eq,inf_comm]

theorem middle_iff (hj : j ≤ N) (h : Joint A B) (m : Middle g A B d) :
    Solution g (parts N j) (width N j) H ↔
      finrank L H = j+j ∧ ∀ i, j ≤ finrank L (part H (blocks A B d i)) := by
  rw [solution_iff hj, Meets]
  exact and_congr_right fun _ => forall_congr' fun i => by rw [m i,part_dim _ (h.inj d i)]

theorem plane_solves (hj : j ≤ N) (h : Joint A B) (m : Middle g A B d)
    {s : Finset (Fin N)} (hs : s.card = j) :
    Solution g (parts N j) (width N j) (plane A B s) := by
  rw [middle_iff hj h m]
  refine ⟨by rw [plane,h.paired_dim,axes_dim,hs],fun i => ?_⟩
  refine le_trans (axes_dim L s |>.trans hs |>.symm.le) (Submodule.finrank_mono ?_)
  intro x hx
  change blocks A B d i *ᵥ x ∈ plane A B s
  fin_cases i
  · exact Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  · change (A+B) *ᵥ x ∈ _
    rw [Matrix.add_mulVec]
    exact (h.mem _ _ _ _).mpr ⟨hx,hx⟩
  change (A+B * diagonal d) *ᵥ x ∈ _
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec]
  exact (h.mem _ _ _ _).mpr ⟨hx,axes_stable d s x hx⟩

private theorem split_plane (h : Joint A B) (rank : finrank L H = j+j)
    (ra : j ≤ finrank L (part H A)) (rb : j ≤ finrank L (part H B)) :
    H = paired A B (part H A) (part H B) ∧
    finrank L (part H A) = j ∧ finrank L (part H B) = j := by
  have le : paired A B (part H A) (part H B) ≤ H :=
    sup_le (Submodule.map_comap_le _ _) (Submodule.map_comap_le _ _)
  have e := Submodule.finrank_mono le
  rw [h.paired_dim] at e
  exact ⟨(Submodule.eq_of_le_of_finrank_eq le (by rw [h.paired_dim]; omega)).symm,
    by omega, by omega⟩

theorem solutions_classified (hj : j ≤ N) (h : Joint A B) (m : Middle g A B d)
    (hd : Function.Injective d) (hs : Solution g (parts N j) (width N j) H) :
    ∃ s : Finset (Fin N), s.card = j ∧ H = plane A B s := by
  obtain ⟨r,hm⟩ := (middle_iff hj h m).mp hs
  obtain ⟨e,ra,rb⟩ := split_plane h r (hm 0) (hm 1)
  have lo : part H (blocks A B d 2) ≤ part H A ⊓ part H B := by
    intro x hx
    change (A+B) *ᵥ x ∈ H at hx
    rw [e,Matrix.add_mulVec] at hx
    exact (h.mem _ _ x x).mp hx
  have g₂ := hm 2
  have la := lo.trans inf_le_left
  have lb := lo.trans inf_le_right
  have eq : part H A = part H B :=
    (Submodule.eq_of_le_of_finrank_eq la (le_antisymm (Submodule.finrank_mono la)
      (ra.le.trans g₂))).symm.trans
    (Submodule.eq_of_le_of_finrank_eq lb (le_antisymm (Submodule.finrank_mono lb)
      (rb.le.trans g₂)))
  have both (x : Vec N L) (hx : x ∈ part H (blocks A B d 3)) :
      x ∈ part H A ∧ diagonal d *ᵥ x ∈ part H B := by
    change (A+B*diagonal d) *ᵥ x ∈ H at hx
    rw [e,Matrix.add_mulVec,← Matrix.mulVec_mulVec] at hx
    exact (h.mem _ _ _ _).mp hx
  have le : part H (blocks A B d 3) ≤ part H A := fun x hx => (both x hx).1
  have ee := Submodule.eq_of_le_of_finrank_eq le (le_antisymm (Submodule.finrank_mono le)
    (ra.le.trans (hm 3)))
  obtain ⟨s,es⟩ := invariant_axes hd (U := part H A) (fun x hx => by
    rw [eq]
    exact (both x (ee.symm ▸ hx)).2)
  refine ⟨s, (axes_dim L s).symm.trans (es ▸ ra), e.trans ?_⟩
  rw [← eq,es,plane]

end ThreePlane.Exchange.Four
