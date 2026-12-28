module

public import ThreeGlobal.ExchangeUniDegree

/-!
# Combining equal terms of sparse univariate codes

Words are compared up to permutation, without requiring an order on the
variables. Compress both polynomial entries of a rational coefficient at
input and after each addition. The zero-denominator convention is preserved.
-/

@[expose] public section
namespace ThreePlane.Compute.Code.Normal

open MvPolynomial

variable {A R σ : Type} [CommRing R] {v : A → R} {o : Ops A} {f : A → A}

def keep (o : Ops A) (s : List σ) (a : A) (p : Raw σ A) : Raw σ A :=
  if o.eq a (o.num 0) then p else (s,a)::p

private theorem read_keep (M : Models o v) (s : List σ) (a : A) (p : Raw σ A) :
    Raw.read v (keep o s a p) = monomial (Raw.expo s) (v a) + Raw.read v p := by
  rw [keep]
  split
  next eq =>
    have h := (M.eq _ _).mp eq
    rw [M.num,Int.cast_zero] at h
    rw [h,map_zero,zero_add]
  rfl

variable [DecidableEq σ]

def addTerm (o : Ops A) (f : A → A) (s : List σ) (a : A) : Raw σ A → Raw σ A
  | [] => keep o s a []
  | (t,b)::p =>
    if s.Perm t then keep o s (f (o.add a b)) p
    else (t,b)::addTerm o f s a p

def combine (o : Ops A) (f : A → A) (p : Raw σ A) : Raw σ A :=
  p.foldl (fun q t => addTerm o f t.1 (f t.2) q) []

private theorem read_addTerm (M : Models o v) (hf : ∀ a, v (f a) = v a)
    (s : List σ) (a : A) (p : Raw σ A) :
    Raw.read v (addTerm o f s a p) = monomial (Raw.expo s) (v a) + Raw.read v p := by
  induction p with
  | nil => exact read_keep M s a []
  | cons t p ih =>
    obtain ⟨t,b⟩ := t
    rw [addTerm]
    split
    next eq =>
      rw [read_keep M,hf,M.add,(Raw.perm_iff ..).mp eq,map_add,Raw.read,add_assoc]
    rw [Raw.read,ih,Raw.read,add_left_comm]

theorem read_combine (M : Models o v) (hf : ∀ a, v (f a) = v a) (p : Raw σ A) :
    Raw.read v (combine o f p) = Raw.read v p := by
  have loop (q : Raw σ A) :
      Raw.read v (p.foldl (fun r t => addTerm o f t.1 (f t.2) r) q) =
        Raw.read v p + Raw.read v q := by
    induction p generalizing q with
    | nil => simp [Raw.read]
    | cons t p ih =>
      obtain ⟨s,a⟩ := t
      rw [List.foldl_cons,ih,read_addTerm M hf,hf,Raw.read]
      ac_rfl
  rw [combine,loop,Raw.read,add_zero]

variable {T : Type} [DecidableEq T]

def integer (p : Raw T ℤ) : Raw T ℤ := combine integers id p

theorem read_integer (p : Raw T ℤ) : Raw.read id (integer p) = Raw.read id p :=
  read_combine integers_model (fun _ => rfl) p

def fraction (a : RF T) : RF T :=
  (integer a.1,Fractions.den (Raw.ops integers T) (integer a.2))

theorem read_fraction (a : RF T) : RF.read (fraction a) = RF.read a := by
  have M := Raw.model (σ := T) integers_model
  have den : Raw.read id (Fractions.den (Raw.ops integers T) (integer a.2)) =
      Raw.read id (Fractions.den (Raw.ops integers T) a.2) := by
    simp only [Fractions.den,M.eq,read_integer]
    split
    · rfl
    exact read_integer _
  simp only [RF.read,Fractions.read,fraction,Fractions.den_eq M (Fractions.den_ne M _),
    read_integer,den]

/-- Keep a common denominator when two normalized codes have the same
denominator. Cross multiplication here could raise it to a large power. -/
def plus (a b : RF T) : RF T :=
  if a.2 = b.2 then (a.1 ++ b.1,a.2) else (RF.ops T).add a b

def fractionOps (T : Type) [DecidableEq T] : Ops (RF T) :=
  { RF.ops T with add := plus }

private theorem fraction_model : Models (fractionOps T) RF.read := by
  refine ⟨RF.model.onto,RF.model.num,?_,RF.model.mul,RF.model.eq⟩
  intro a b
  change RF.read (plus a b) = _
  rw [plus]
  split
  next same => simp only [RF.read,Fractions.read,same,Raw.read_add,map_add,add_div]
  exact RF.model.add _ _

def norm (p : Uni T) : Uni T := combine (fractionOps T) fraction p

theorem read_norm (p : Uni T) : readU (norm p) = readU p := by
  simp only [readU,readM,norm,read_combine fraction_model read_fraction]

/-- At most one term per exponent and no zero coefficients. -/
structure Clean (v : A → R) (p : Raw σ A) : Prop where
  unique : (p.map fun t => Raw.expo t.1).Nodup
  nonzero : ∀ t ∈ p, v t.2 ≠ 0

omit [DecidableEq σ] in
private theorem clean_keep (M : Models o v) (s : List σ) (a : A) {p : Raw σ A}
    (h : Clean v p) (fresh : Raw.expo s ∉ p.map (fun t => Raw.expo t.1)) :
    Clean v (keep o s a p) := by
  rw [keep]
  split
  · exact h
  next ne =>
    have nz : v a ≠ 0 := fun z => ne ((M.eq ..).mpr (by rw [z,M.num,Int.cast_zero]))
    exact ⟨List.nodup_cons.mpr ⟨fresh,h.unique⟩,
      List.forall_mem_cons.mpr ⟨nz,h.nonzero⟩⟩

private theorem avoids (o : Ops A) (f : A → A) (s : List σ) (a : A)
    (p : Raw σ A) (d : σ →₀ ℕ) (ne : d ≠ Raw.expo s)
    (h : d ∉ p.map (fun t => Raw.expo t.1)) :
    d ∉ (addTerm o f s a p).map (fun t => Raw.expo t.1) := by
  induction p with
  | nil =>
    rw [addTerm,keep]
    split <;> simp [ne]
  | cons t p ih =>
    obtain ⟨t,b⟩ := t
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [addTerm]
    split
    · rw [keep]
      split
      · exact h.2
      simpa only [List.map_cons,List.mem_cons,not_or] using And.intro ne h.2
    simpa only [List.map_cons,List.mem_cons,not_or] using And.intro h.1 (ih h.2)

private theorem clean_addTerm (M : Models o v) (f : A → A) (s : List σ) (a : A)
    {p : Raw σ A} (h : Clean v p) : Clean v (addTerm o f s a p) := by
  induction p with
  | nil => exact clean_keep M s a h (by simp)
  | cons t p ih =>
    obtain ⟨t,b⟩ := t
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h.unique
    obtain ⟨nz,rest⟩ := List.forall_mem_cons.mp h.nonzero
    rw [addTerm]
    split
    next eq =>
      apply clean_keep M _ _ ⟨tail,rest⟩
      rw [(Raw.perm_iff ..).mp eq]
      exact fresh
    next diff =>
      have next := ih ⟨tail,rest⟩
      have neq : Raw.expo t ≠ Raw.expo s := Ne.symm (mt (Raw.perm_iff ..).mpr diff)
      exact ⟨List.nodup_cons.mpr ⟨avoids o f s a p _ neq fresh,next.unique⟩,
        List.forall_mem_cons.mpr ⟨nz,next.nonzero⟩⟩

theorem clean_combine (M : Models o v) (f : A → A) (p : Raw σ A) :
    Clean v (combine o f p) := by
  have loop (q : Raw σ A) (hq : Clean v q) :
      Clean v (p.foldl (fun r t => addTerm o f t.1 (f t.2) r) q) := by
    induction p generalizing q with
    | nil => exact hq
    | cons t p ih => exact ih _ (clean_addTerm M f _ _ hq)
  exact loop [] ⟨by simp,by simp⟩

theorem clean_integer (p : Raw T ℤ) : Clean id (integer p) :=
  clean_combine integers_model id p

theorem clean_norm (p : Uni T) : Clean RF.read (norm p) :=
  clean_combine fraction_model fraction p

omit [DecidableEq σ] in
theorem Clean.coeff {p : Raw σ A} (h : Clean v p) (t : List σ × A) (ht : t ∈ p) :
    (Raw.read v p).coeff (Raw.expo t.1) = v t.2 := by
  classical
  induction p with
  | nil => simp at ht
  | cons b p ih =>
    obtain ⟨s,a⟩ := b
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h.unique
    have rest := (List.forall_mem_cons.mp h.nonzero).2
    rw [Raw.read,AddMonoidAlgebra.coeff_add,add_apply,MvPolynomial.coeff_monomial]
    rcases List.mem_cons.mp ht with rfl|inTail
    · have z := Raw.missing (v := v) p (Raw.expo s)
        (fun b hb e => fresh (List.mem_map.mpr ⟨b,hb,e.symm⟩))
      simp [z]
    have ne : Raw.expo t.1 ≠ Raw.expo s :=
      fun eq => fresh (List.mem_map.mpr ⟨t,inTail,eq⟩)
    rw [ite_eq_right ne,zero_add]
    exact ih ⟨tail,rest⟩ inTail

private theorem from_combine (o : Ops A) (f : A → A) (p : Raw σ A) :
    ∀ t ∈ combine o f p, ∃ a, f a = t.2 := by
  let P := fun q : Raw σ A => ∀ t ∈ q, ∃ a, f a = t.2
  have save (q : Raw σ A) (hq : P q) (s : List σ) (a : A) : P (keep o s (f a) q) := by
    rw [keep]
    split
    · exact hq
    exact List.forall_mem_cons.mpr ⟨⟨a,rfl⟩,hq⟩
  have push (q : Raw σ A) (hq : P q) (s : List σ) (a : A) :
      P (addTerm o f s (f a) q) := by
    induction q with
    | nil => exact save _ hq _ _
    | cons t q ih =>
      obtain ⟨u,b⟩ := t
      obtain ⟨hb,rest⟩ := List.forall_mem_cons.mp hq
      rw [addTerm]
      split
      · exact save _ rest _ _
      exact List.forall_mem_cons.mpr ⟨hb,ih rest⟩
  have loop (q : Raw σ A) (hq : P q) :
      P (p.foldl (fun r t => addTerm o f t.1 (f t.2) r) q) := by
    induction p generalizing q with
    | nil => exact hq
    | cons t p ih => exact ih _ (push _ hq _ _)
  exact loop [] (by simp [P])

/-- Both parts of every retained rational coefficient have distinct
exponents and nonzero terms. The denominator represents a nonzero polynomial. -/
theorem norm_coefficients (p : Uni T) (t : List Unit × RF T) (ht : t ∈ norm p) :
    Clean id t.2.1 ∧ Clean id t.2.2 ∧ Raw.read id t.2.2 ≠ 0 := by
  obtain ⟨a,ha⟩ := from_combine (fractionOps T) fraction p t ht
  rw [← ha]
  refine ⟨clean_integer _,?_,Fractions.den_ne (Raw.model integers_model) _⟩
  change Clean id (Fractions.den (Raw.ops integers T) (integer a.2))
  rw [Fractions.den]
  split
  · exact clean_integer (Raw.con 1 : Raw T ℤ)
  exact clean_integer _

private theorem combine_clean (M : Models o v) (f : A → A) {p : Raw σ A}
    (hp : Clean v p) (fixed : ∀ t ∈ p, f t.2 = t.2) : combine o f p = p := by
  have append (s : List σ) (a : A) (q : Raw σ A) (nz : v a ≠ 0)
      (new : Raw.expo s ∉ q.map (fun t => Raw.expo t.1)) :
      addTerm o f s a q = q ++ [(s,a)] := by
    induction q with
    | nil =>
      have keepA : o.eq a (o.num 0) ≠ true := by
        rw [ne_eq,M.eq,M.num,Int.cast_zero]
        exact nz
      rw [addTerm,keep,ite_eq_right keepA]
      rfl
    | cons t q ih =>
      obtain ⟨b,c⟩ := t
      simp only [List.map_cons,List.mem_cons,not_or] at new
      rw [addTerm,ite_eq_right (mt (Raw.perm_iff ..).mp new.1),ih new.2,List.cons_append]
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p t ih =>
    obtain ⟨s,a⟩ := t
    have nd := hp.unique
    rw [List.map_append,List.nodup_append_comm] at nd
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have rest : Clean v p := ⟨unique,fun t ht => hp.nonzero t (List.mem_append_left _ ht)⟩
    have eq := ih rest (fun u hu => fixed u (List.mem_append_left _ hu))
    have last : (s,a) ∈ p ++ [(s,a)] := by simp
    have keepA : f a = a := fixed _ last
    simp only [combine,List.foldl_append,List.foldl_cons,List.foldl_nil] at eq ⊢
    rw [eq,keepA,append s a p (hp.nonzero _ last) fresh]

theorem norm_norm (p : Uni T) : norm (norm p) = norm p := by
  apply combine_clean fraction_model fraction (clean_norm p)
  intro t ht
  obtain ⟨num,den,h⟩ := norm_coefficients p t ht
  have a : integer t.2.1 = t.2.1 :=
    combine_clean integers_model id num (fun _ _ => rfl)
  have b : integer t.2.2 = t.2.2 :=
    combine_clean integers_model id den (fun _ _ => rfl)
  rw [fraction,a,b,Fractions.den_eq (Raw.model integers_model) h]

theorem coeff_of_mem {p : Uni T} {t : List Unit × RF T} (ht : t ∈ norm p) :
    (readU p).coeff t.1.length = RF.read t.2 := by
  rw [← read_norm p,readU,MvPolynomial.coeff_uniqueAlgEquiv,← unit_expo]
  exact (clean_norm p).coeff t ht

theorem norm_eq_nil_iff (p : Uni T) : norm p = [] ↔ readU p = 0 := by
  constructor
  · intro empty
    rw [← read_norm p,empty]
    simp [readU,readM,Raw.read]
  intro z
  by_contra ne
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ ne
  exact (clean_norm p).nonzero t ht ((coeff_of_mem ht).symm.trans (by rw [z,Polynomial.coeff_zero]))

theorem deg_norm (p : Uni T) : deg (norm p) = deg p := by
  rw [deg_eq,read_norm,deg_eq]

theorem length_norm (p : Uni T) : (norm p).length ≤ deg p + 1 := by
  let ns := (norm p).map (fun t => t.1.length)
  have clean := clean_norm p
  have nd : ns.Nodup := by
    apply List.Nodup.of_map (f := fun i : ℕ => Finsupp.single (default : Unit) i)
    simpa only [ns,List.map_map,Function.comp_def,unit_expo] using clean.unique
  have sub : ns.toFinset ⊆ Finset.range (deg p + 1) := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have cf := coeff_of_mem ht
    rw [Finset.mem_range,Nat.lt_succ_iff,deg_eq]
    exact Polynomial.le_natDegree_of_ne_zero (by rw [cf]; exact clean.nonzero t ht)
  have len := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,Finset.card_range] at len
  simpa only [ns,List.length_map] using len

end ThreePlane.Compute.Code.Normal
