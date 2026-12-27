module

public import ThreeGlobal.BranchExposedLabel
public import ThreeGlobal.BranchLabelRationalPacket
public import ThreeGlobal.BranchVertical

/-!
# Vertical ramification for all balanced marks with the four zero pairings
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}


open Branch Block Obstruction ThreePlane.Cover Residual

variable (g : PacketChart K t) {ar : ι → Arrows n L} {X : g.Graphs L}
    {T : Fiber ar t} {P : Fiber ar r}


variable [Fintype ι] [CharZero K] [IsAlgClosed L]

/-- Every algebraic label fixed by the pair of packets is rational on the
two induced cuts, in all their incidence charts. No assumption on the
dimensions of the varieties of cuts is required. -/
theorem exposed (p : Problem K ar r) (q : Problem K ar t)
    (hx : g.packet X = T.val) (he : CliqueEuler r t (rk (P.val ⊓ T.val)))
    {z : L} (hz : IsAlgebraic (coordField K (g.labels X ar)) z)
    (label : ∀ f : fixing K ar, action K ar t f T = T → action K ar r f P = P → f.val z = z) :
    Chart.Exposed K (g.restriction X ar) (g.quotient X ar)
      (g.insidePart X P.val) (g.outsidePart X P.val) z := by
  have ht : preserved ar (g.packet X) := hx.symm ▸ T.property.1
  have u : 0 ≤ rk (P.val ⊓ T.val) := rk_nonneg _
  have v : 0 ≤ r - rk (P.val ⊓ T.val) := by
    have v : 0 ≤ ranks (g.outsidePart X P.val) := fun _ => Int.natCast_nonneg _
    rwa [g.outsidePart_ranks,P.property.2,hx] at v
  have d : asInt g.inside = t := (g.rank_inside X).trans (hx ▸ T.property.2)
  have e : asInt g.outside = dims ι n - t := by rw [g.rank_outside X,hx,T.property.2]
  unfold Chart.Exposed
  rw [g.insidePart_ranks,g.outsidePart_ranks,hx,P.property.2]
  intro a x b y hm ha hn hb
  obtain ⟨F,corner,holds⟩ := g.split_exists ht P.property.1 a x b y hm ha hn hb
  have lift : a.LiftEquation b x y (g.extensionBlock X ar) F := fun i => (corner i).symm
  have free := g.cutTuple_free a b x y F q hx hm hn lift
    (CliqueEuler.pair_card a b he u v d e p.zero)
  exact ⟨free.comp Sum.inl Sum.inl_injective,
    g.label_on_cuts a b x y F hx hm hn lift holds free hz label,
    CliqueEuler.orthogonal a b he u v d e⟩

end PacketChart

open Block Wreath

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [IsAlgClosed L]
    [CharZero K] [Fintype ι] {n : ℕ} {ar : ι → Arrows n L}

/-- A nontrivial motion at fixed mark is witnessed by inertia at a
divisor of the original affine arrow space. -/
theorem vertical_exists : VerticalExists K ar := by
  intro r t p q P T he f hf ne
  obtain ⟨g,X,_,hx,_⟩ := PacketChart.common K T.property.2 T.property.2
  obtain ⟨a,Y,_,hy,_⟩ := PacketChart.common K P.property.2 P.property.2
  rcases g.horizontal_label a q p hx hy hf ne with yes | ⟨z,hz,hn,h⟩
  · exact yes
  have ht : preserved ar (g.packet X) := hx.symm ▸ T.property.1
  have label := g.fixed_label a hx hy h
  exact g.exposed_inertia q p hx (g.insidePart_keeps ht P.property.1)
    (g.outsidePart_keeps ht P.property.1) hz (g.exposed p q hx he hz label) label hf hn

theorem Problem.recursive (p : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r)) :
    Recursive (action K ar r) := p.recursive_of_vertical vertical_exists pos

end ThreePlane.Exchange
