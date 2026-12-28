import ThreeGlobal.ExchangePartitionMethods
import checks.PartitionConsumer

/- Independent consumer for arbitrary finite sets of labels.
   The user supplies only numbers, a labeling equivalence and partitions. -/
namespace PartitionReview
open Equiv OrdinarySchubert OrdinarySchubert.Partitions
open ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Compute
open ThreePlane.Exchange ThreePlane.Exchange.Wreath
open ThreePlane.Exchange.Algorithm.Extension

variable {ι : Type} {k m N n : ℕ} {a : ι → Fin k → ℕ}

def serialize (e : ι ≃ Fin N) (a : ι → Fin k → ℕ) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn (a (e.symm j))

theorem serialized [Fintype ι] (e : ι ≃ Fin N) (s : Shape a (k+m) m) :
    Fits k m (serialize e a) ∧
      ∃ f : ι ≃ Fin (serialize e a).length, ∀ i, rows k (serialize e a) (f i) = a i := by
  let f := e.trans (finCongr (show N = (serialize e a).length by simp [serialize]))
  have same (i : ι) : rows k (serialize e a) (f i) = a i := by
    funext j
    unfold rows
    rw [List.getElem?_eq_getElem]
    · simp [serialize, f]
      change a (e.symm (e i)) j = a i j
      rw [e.symm_apply_apply]
    · simp [serialize]
  refine ⟨(validInput_iff ..).mpr ⟨?_,rfl,?_,?_,?_⟩,f,same⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    simp
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [same]
    exact s.rows j
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [same]
    exact s.bound j
  · rw [← s.area]
    exact (Fintype.sum_equiv f _ _ fun i => by rw [same]).symm

noncomputable section

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]

theorem arbitrary (e : ι ≃ Fin N) (a : ι → Fin k → ℕ)
    (hn : n = k + m) (hr : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m)
    (ha : ∑ i, ∑ j, a i j = k*m) :
    let ans := Compute.classify k m (serialize e a)
    let X := Planes K n m a
    Finite X ∧ ((ans = .zero ∧ IsEmpty X) ∨
      ∃ d xs, ans = .positive d xs ∧ 0 < d ∧ Nat.card X = d ∧
       Indexed (fun p : Perm X => ∃ g, ∀ P, Moves g P (p P)) xs) := by
  subst n
  let s : Shape a (k+m) m := ⟨rfl,hr,hb,ha⟩
  obtain ⟨v,t,r⟩ := serialized e s
  let l := serialize e a
  obtain ⟨f,hf⟩ := relabel K s ((validInput_iff ..).mp v).2 t r
  obtain ⟨bad,fin,zero,_,yes,_⟩ := correct K k m l
  change Finite (ExplicitFlagAudit.PL m a (ExplicitFlagAudit.columns K ι (k+m))) ∧
    ((Compute.classify k m l = .zero ∧
      IsEmpty (ExplicitFlagAudit.PL m a (ExplicitFlagAudit.columns K ι (k+m)))) ∨
      ∃ d xs, Compute.classify k m l = .positive d xs ∧ 0 < d ∧
        Nat.card (ExplicitFlagAudit.PL m a (ExplicitFlagAudit.columns K ι (k+m))) = d ∧
        Indexed (fun p : Perm (ExplicitFlagAudit.PL m a (ExplicitFlagAudit.columns K ι (k+m))) =>
          ∃ g, ∀ P, ExplicitFlagAudit.actsP g P (p P)) xs)
  rw [ExplicitFlagAudit.columns_eq]
  have count := (Nat.card_congr f).trans (point_count K k m l).symm
  have hfin := fin v
  change Finite (ExplicitFlagAudit.PL m (rows k l)
    (ExplicitFlagAudit.columns K (Fin l.length) (k+m))) at hfin
  rw [ExplicitFlagAudit.columns_eq] at hfin
  have finite := f.finite_iff.mpr hfin
  refine ⟨finite,?_⟩
  cases h : Compute.classify k m l with
  | invalid why => exact (bad.mp ⟨why,h⟩ v).elim
  | zero =>
    have he := (zero.mp h).2
    have hz := count.trans (Nat.card_eq_zero.mpr (.inl he))
    exact .inl ⟨rfl,(Nat.card_eq_zero.mp hz).resolve_right (fun i => i.not_finite finite)⟩
  | positive d xs =>
    obtain ⟨_,pos,cd,g⟩ := (yes d xs).mp h
    refine .inr ⟨d,xs,rfl,pos,count.trans cd,?_⟩
    have act := ((image_iff K k m l xs).mp g).transfer hf.symm
    convert to_indexed act using 1
    apply iff_of_eq
    apply congrArg (fun Q => Indexed Q xs)
    ext p
    refine exists_congr fun σ => ?_
    simp only [ExplicitFlagAudit.vector_move K (k+m) m a]
    exact ⟨fun t => Equiv.ext t,fun h X => DFunLike.congr_fun h X⟩

theorem recover_forward : Forward := by
  intro K ι _ _ _ _ n m k a hn hr hb ha
  obtain ⟨finite,h⟩ := arbitrary K (Fintype.equivFin ι) a hn hr hb ha
  refine ⟨finite,fun pos => (forget _).mp ?_⟩
  rcases h with ⟨_,empty⟩|⟨d,xs,_,_,_,g⟩
  · exact (empty.false pos.some).elim
  exact ⟨xs,g⟩
end

theorem raw_candidates (ι : Type) [Fintype ι] [Encodable ι] [DecidableEq ι] (n : ℕ) :
    (Algorithm.candidates ι n).length = (n+1)^(Fintype.card ι * (n+1)+1) := by
  simp only [Algorithm.candidates, Algorithm.Projection.enum, List.length_map, Finset.length_sort,
    Finset.card_univ, Fintype.card_fun, Pair.ArmVertex, Fintype.card_fin, Fintype.card_option,
    Fintype.card_prod]

example : (Algorithm.candidates (Fin 4) 4).length = 476837158203125 := by
  rw [raw_candidates, Fintype.card_fin]
  decide

theorem packets_correct :
    Correct Algorithm.byPackets Answer.invalid Answer.zero Answer.positive := by
  rw [show Algorithm.byPackets = Compute.classify from
    funext fun k => funext fun m => funext (Algorithm.byPackets_eq k m)]
  exact correct

theorem normalized_correct :
    Correct normalized Answer.invalid Answer.zero Answer.positive := by
  rw [show normalized = Compute.classify from
    funext fun k => funext fun m => funext (normalized_eq k m)]
  exact correct

#guard Algorithm.byPackets 0 0 [] == .positive 1 []
#guard Algorithm.byPackets 0 0 [[],[],[]] == .positive 1 []
#guard Algorithm.byPackets 2 2 [[0,1],[1],[2]] == .invalid (.increase 0 0 1 0 1)
#guard normalized 2 2 [[1,0,0],[1],[1],[1]] == .invalid (.height 0 3 2)
#guard normalized 0 7 [[]] == .positive 1 []
#guard normalized 6 8 [[3,0], [7,7], [1,1,1,1,0,0], [3], [7,7,0], [], [3], [3], [1,1,1,1]] ==
  .positive 12 [(4,1),(3,1)]
#guard normalized 8 10 [[2,2,0],[7,7], [3,3,3,3,3,3], [2,2], [7,7,0,0],
    [3,3,3,3,3,3], [2,2], [2,2]] == .positive 60 [(4,2),(5,2)]

#print axioms arbitrary
#print axioms recover_forward
#print axioms packets_correct
#print axioms normalized_correct
theorem accelerated_correct :
    Correct accelerated Answer.invalid Answer.zero Answer.positive := by
  rw [show accelerated = Compute.classify from
    funext fun k => funext fun m => funext (accelerated_eq k m)]
  exact correct

theorem degree_correct :
    Correct Row.fromDegree Answer.invalid Answer.zero Answer.positive := by
  rw [show Row.fromDegree = Compute.classify from
    funext fun k => funext fun m => funext (Row.fromDegree_eq k m)]
  exact correct

#print axioms accelerated_correct
#print axioms degree_correct
end PartitionReview
