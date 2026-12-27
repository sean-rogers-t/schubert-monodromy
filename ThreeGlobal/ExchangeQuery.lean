module

public import ThreeGlobal.ExchangeQueryAdaptive

/-!
# Minimum test sets and matching decision trees

Minimum recognizing sets consist of exactly one informative test per
bit. Reading those tests in a fixed order suffices to recover the full
orientation code. This is an existence result, using a choice of
representatives of answer lists.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

variable {D B T A : Type} {code : D → B → Bool} {value : T → D → A}
    {d₀ : D} {good : T → Prop} {t : T} {b c : B}

theorem minimal_tests_iff [Finite B] (onto : Function.Surjective code)
    (single : OneBit code value) (d₀ : D) (U : Finset T) :
    (U.card = Nat.card B ∧ ∀ d, (∀ t ∈ U, value t d = value t d₀) → code d = code d₀) ↔
      ∃ g : B ≃ U, ∀ b, ReadsBit code value (g b).val b := by
  let := Fintype.ofFinite B
  rw [single.complete_iff onto d₀ (fun t => t ∈ U)]
  constructor
  · rintro ⟨size,seen⟩
    choose f mem h using seen
    let g : B → U := fun b => ⟨f b,mem b⟩
    have inj : Function.Injective g := by
      intro b c eq
      have same : f b = f c := congrArg Subtype.val eq
      exact (h b).unique onto (same.symm ▸ h c)
    have bij := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj,by rw [Fintype.card_coe,size,Nat.card_eq_fintype_card]⟩
    exact ⟨Equiv.ofBijective g bij,h⟩
  rintro ⟨g,h⟩
  exact ⟨by rw [Nat.card_eq_fintype_card,Fintype.card_congr g,Fintype.card_coe],
    fun b => ⟨_,(g b).property,h b⟩⟩

namespace QueryTree

variable {R : Type}

def collect : List T → (List A → R) → QueryTree T A R
  | [], f => .done (f [])
  | t :: ts, f => .ask t fun a => collect ts (fun l => f (a :: l))

theorem collect_path (ts : List T) (f : List A → R) (answer : T → A) :
    (collect ts f).path answer = ts := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => rw [collect,path,ih]

theorem collect_run (ts : List T) (f : List A → R) (answer : T → A) :
    (collect ts f).run answer = f (ts.map answer) := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => rw [collect,run,ih,List.map_cons]

end QueryTree

theorem optimal_tree [Finite B] (onto : Function.Surjective code) (single : OneBit code value)
    (complete : ∀ d, (∀ t, good t → value t d = value t d₀) → code d = code d₀) :
    ∃ (q : QueryTree T A (B → Bool)) (ts : List T), ts.length = Nat.card B ∧
      ts.Nodup ∧ (∀ t ∈ ts, good t) ∧ (∀ answer, q.path answer = ts) ∧
      ∀ d, q.run (fun t => value t d) = code d := by
  classical
  obtain ⟨U,size,allow,sep⟩ := optimal_tests onto single complete
  let response (d : D) := U.toList.map (fun t => value t d)
  let decode (l : List A) := if h : ∃ d, response d = l then code h.choose else code d₀
  refine ⟨QueryTree.collect U.toList decode,U.toList,U.length_toList.trans size,
    U.nodup_toList,fun t ht => allow t (Finset.mem_toList.mp ht),QueryTree.collect_path _ _,?_⟩
  intro d
  rw [QueryTree.collect_run]
  have ok : ∃ e, response e = response d := ⟨d,rfl⟩
  change decode (response d) = _
  rw [show decode _ = _ from dite_eq_left ok]
  exact (sep _ _).mp fun t ht => List.map_inj_left.mp ok.choose_spec t (Finset.mem_toList.mpr ht)

end ThreePlane.Exchange.Wreath
