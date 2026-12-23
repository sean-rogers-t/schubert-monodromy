# Independent review of the full incidence and its generic action

**Verdict, 22 December 2026.** I find the formal passage valid. In the product of full flag cells, the theorem starts from the determinantal Schubert projection itself. It derives a transposition on the unmarked geometric generic solutions from the existence of a geometric height-one fiber with a nonzero vertical tangent. The action on scheme points and the action on subspaces agree for **each** field automorphism. The proof constructs the finite normal domain it needs, simultaneously over the whole trait.

I was assigned the integrated proof and its intended conclusion as an internal independent reader. I had the earlier project checkpoints. I checked definitions, tried to falsify the parametrization, traced the count and action, and compiled separate consumers before consulting the earlier [passage](ThreePassageAudit.md) and [parameter](ThreeParameterReview.md) reviews. The local conormal and double-point theorems are inputs to this review. The final section gives a separate nonvacuity calculation.

## Statement and limits

In [Monodromy.lean](ThreeBridge/Monodromy.lean) and [SchemeAction.lean](ThreeBridge/SchemeAction.lean), take a characteristic-zero field $K$, finitely many ordered flags, $n=k+m$, $k\le3$, and partitions in the $k$ by $m$ rectangle of total area $km$. Put $R=K[x_{ijr}:j<r]$, $F=\operatorname{Frac}R$, and $E=\overline F$. Positivity requires one solution over $E$ at the generic tuple. A special tuple $x$ takes values in an algebraically closed extension $L/K$ and $\ker(R\to L)$ has height one. Let $d$ and $e$ count distinct geometric solutions at the generic and special tuples, respectively.

* Both counts are finite and positive. The formula is $d=e+\mathbf 1_{\mathrm{Branch}}$. [Tangent.lean](ThreeBridge/Tangent.lean) tests whether two different lifts over $L[\epsilon]/(\epsilon^2)$ have the same reduction. [TraitFiber.lean](ThreeBridge/TraitFiber.lean) keeps the base map constant even to first order.
* Either this test or $e<d$ gives an element of $\operatorname{Aut}_F(E)$ interchanging two distinct solutions and fixing all others. A strict drop already implies positivity. The same group acts transitively even without a branch hypothesis in [Transitive.lean](ThreeBridge/Transitive.lean), given the height-one specialization. [SchemeAction.lean](ThreeBridge/SchemeAction.lean) transports both results to the scheme action.
* With $K=\mathbb C$ this is geometric generic Galois monodromy. Over nonclosed $K$ the displayed group is the arithmetic group acting on geometric points. The conclusions concern a permutation. They do not specify a loop or an element of an absolute inertia subgroup. The proof does construct a specialization-preserving automorphism on a finite Galois closure.
* The result is on a product of big cells. The generic point of a divisor of this affine base has the required height. A numerical tuple over $K=\mathbb C$ in a cell of dimension greater than one has higher codimension. Using the full flag variety outside this chart or comparing the field action with complex path lifting would be additional arguments.
* Producing a branch for every problem of degree greater than one and deriving the full symmetric group in general remain separate. The implication to full symmetry in these declarations assumes double transitivity. A transitive group containing a swap can still preserve blocks, as the dihedral group on the vertices of a square does.

## Adversarial checks

**Coordinates and the entire fiber.** With one-based Schubert index $j$, the flag step is $p=m+j-a_{ij}$ and the bound on the rank of $H\to V/F_p$ is $k-j$. Lean uses $j.\mathrm{val}+1$ for this index. The cell variable $(i,c,r)$ occupies row $r$, column $c$ with $c<r$. The suffix rows of the adjugate start at zero-based row $p$ and generate the annihilator of the first $p$ columns. [RowsCell.lean](ThreeBridge/RowsCell.lean), [Ideal.lean](ThreeBridge/Ideal.lean) and [Closed.lean](ThreeBridge/Closed.lean) use determinants of size $k-j+1$ and commute with arbitrary ring maps. The Grassmannian index $m$ is quotient rank. Dropping the empty coordinate block leaves exactly the desired embedded rank-$k$ summand. Neither frames nor incidence witnesses distinguish sheets.

**Could the agreement of the parametrization hold only over fields?** In [PackedCell.lean](ThreeBridge/PackedCell.lean), height refers to the residue map of an arbitrary local test ring $A$. After independent upper entries are added, exact ranks apply at this field point. A rank-size minor has unit determinant in $A$. Its inverse corrects a lifted kernel vector on the pivot rows. The larger minors vanish in $A$, hence expansion of a bordered determinant forces every remaining row to vanish there too. [AdaptBasis.lean](ThreeBridge/AdaptBasis.lean) chooses independent vectors over the residue field, where the $j$th kernel has dimension $j$. Lifting them gives an invertible matrix $B_i$ in $A$ for each flag. No splitting of $A$ over its residue field is used.

**Could localization be forcing polynomial identities that fail on the generic matrix?** This would invalidate the argument. [Big.lean](ThreeBridge/Big.lean) uses a common ambient frame $T$ with leading columns $X$, together with $B_i$ and sparse frames $S_i$. In actual tests $Z_i=T\operatorname{diag}(B_i,I_m)S_i^{-1}$ equals the lower cell matrix. The generic $Z_i$ need not be lower. [Detector.lean](ThreeBridge/Detector.lean) detects **units** by tests, including units of fractions. A nonzero test exists by properness and the generic witness, so zero is never inverted. The localized polynomial ring $D$ is a normal domain.

[Lower.lean](ThreeBridge/Lower.lean) uses the leading determinants, which evaluate to one, to write $Z_i=L_iU_i$ with $L_i$ lower unitriangular and $U_i$ upper triangular. Every test recovers its original $L_i=Z_i$ after specialization. Over $D$ itself, $L_i^{-1}XB_i=U_i(S_i)_{\mathrm{front}}$ has the required zeros because upper triangular left multiplication preserves each column's final string of zeros. This proves the incidence equations over $D$ directly. [Detects.lean](ThreeBridge/Detects.lean) also recovers the coefficient map on $K$ and each strict lower coordinate, so elements outside the given prime become units.

**Could there be different domains for different branches?** In [Domains.lean](ThreeBridge/Domains.lean) a single $D$ and a single map $\operatorname{Spec}D\to X$ work before any point $z$ over the divisor is chosen. [Tests.lean](ThreeBridge/Tests.lean) applies the lift to $A=\mathcal O_{X,z}$ itself. In [FactorScheme.lean](ThreeBridge/FactorScheme.lean) the cartesian chart is a monomorphism into $X$, and every maximal ideal of its finite algebra $S$ lies over the base closed point. Hence each $S\to S_{\mathfrak m}$ factors through the same $S\to D$. This gives injectivity and reflects divisibility by testing principal-ideal membership at every maximal ideal. An integral fraction $a/b$ of $S$ lies in $D$ after embedding, so $b$ divides $a$ already in $S$. This rules out a nonnormal collision. Surjectivity over the DVR gives faithfulness and finite torsion-free modules there are free.

**Could a simple sheet or a nilpotent be lost?** [Finiteness.lean](ThreeBridge/Finiteness.lean) applies properness to the whole pullback. [Model.lean](ThreeBridge/Model.lean) compares the full fiber algebra with a single graph algebra via the functor on finite-type test algebras, which include both representing objects. The projection works on every field point first, then on the summands over test algebras. [CensusCell.lean](ThreeBridge/CensusCell.lean) descends the count and branch test to the given $L$ using finite-dimensional algebras. The criterion for no branch there is equality of dimension and number of points. The independent upper entries never enter the generic Galois field.

**Could the action be inverted or relabeled?** [Points.lean](ThreeBridge/Points.lean) precomposes with $\operatorname{Spec}\sigma$. Contravariance makes this a left action and induces coordinatewise application of $\sigma$ on vectors. The span of the resulting vectors is the conjugate subspace. [Count.lean](ThreeBridge/Count.lean) proves naturality for the same finite chart. The specialization in [InertiaSpecialize.lean](Schubert/InertiaSpecialize.lean) is onto, and one lost point leaves exactly one two-element fiber. For the chosen map to the residue extension, the transporter preserves the specialization of every sheet and moves one of this pair to the other. Thus the induced permutation is one transposition.

## Reproducible Lean check

I used the local object cache and Lean 4.37.1 with `lean -j1 --stdin`, setting `LEAN_PATH` to the trimmed contents of `.lake/three-plane/leanpath.txt`. The following check uses the intermediate theorems directly and bypasses `incidence_monodromy` and `scheme_monodromy`. It derives a swap on scheme points using the original geometric field, assuming just a strict drop in addition to shape, rank and height. Its auxiliary declarations exist only in this check.

```lean
import ThreeBridge.SchemeAction
import ThreeBridge.CensusFlat

open AlgebraicGeometry MvPolynomial ThreePlane ThreePlane.Bridge
open ThreePlane.Frame ThreePlane.Cover ThreePlane.Trait
open scoped Classical

theorem auditDrop {K L ι : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K] [IsAlgClosed L] [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}
    (s : Shape a n m) (hk : k ≤ 3)
    (ht : (aeval (R := K) x).ker.height = 1)
    (hd : Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) <
      Nat.card ↥(solutions (geometricCell K ι n) a m)) :
    let d := Nat.card ↥(solutions (geometricCell K ι n) a m)
    let e := Nat.card ↥(solutions (cellFrame (cellOver L x)) a m)
    0 < e ∧ d = e + 1 ∧ HasSwap (incidenceAction K n m a) := by
  obtain ⟨⟨H,hH⟩⟩ := (Nat.card_pos_iff.mp ((Nat.zero_le _).trans_lt hd)).1
  have p : ∃ P, Solution (geometricCell K ι n) a m P := ⟨H,hH⟩
  have hp := schubert_parametrized s p (affine_prime (aeval (R := K) x).toRingHom)
    (by rw [affine_prime_ideal]; exact ht)
  obtain ⟨⟨e⟩,_⟩ := cell_specialization s hk p ht
  have he := special_solutions_pos s hk p ht
  have hc := cell_census s hk p ht (Or.inr hp)
  have hb : Branch (schubertMap K n m a)
      (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) := by
    by_contra h
    rw [hc, ite_eq_right h, add_zero] at hd
    exact lt_irrefl _ hd
  rw [ite_eq_left hb] at hc
  have hs := (cell_branch_swap s hk p ht hp hb).1
  exact ⟨by rw [Nat.card_congr e]; exact he, hc,
    HasSwap.transfer _ (equivariant_symm _ (incidence_equivariant K a s.size)) hs⟩

def rowsForCheck (r : ℕ) (i : Option (Fin 4)) (j : Fin 3) : ℕ :=
  if j = 0 then (if i = none then 2*r - 2 else r - 1) else 0
theorem auditShape (r : ℕ) (hr : 2 ≤ r) : Shape (rowsForCheck r) (2*r+1) (2*r-2) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i x y h
    unfold rowsForCheck
    split_ifs <;> omega
  · intro i j
    unfold rowsForCheck
    split_ifs <;> omega
  · simp [rowsForCheck, Fintype.sum_option]
    omega
#print axioms auditDrop
#print axioms auditShape
#print axioms incidence_equivariant
```

The Lean check returned only `propext`, `Classical.choice` and `Quot.sound`. The same axiom set appeared for `schubert_parametrized`, `incidence_count`, `incidence_branch_iff`, `incidence_monodromy`, `monodromy_of_drop`, `incidence_normal_trait`, `incidence_normal_over`, `incidence_domain_over`, `incidence_finite_flat`, `incidence_transitive` and `scheme_monodromy`. I also checked the generic equivariance identity directly from `fieldLifts_apply`, `underlying_map` and `conjugatePlane_eq_fieldImage`. I used the project's compiled objects. The separate clean build and replay are outside this review.

## A test on the geometric pullback

After reviewing `ThreeBridge`, I added a separate proof in [ThreeGlobal/Reduced.lean](ThreeGlobal/Reduced.lean). This extension is my own contribution. The review verdict above covers the indicated `ThreeBridge` statements. Any subsequent claims about divisorial inertia in other modules require separate checking.

For a finite algebra over an algebraically closed field, reducedness implies that all geometric evaluations together detect zero by the Artinian decomposition. Evaluation is onto by comaximality. Conversely, in the absence of a tangent, the algebra is a product of copies of the ground field. Pasting two cartesian squares identifies the geometric pullback with the spectrum of the tensor product. Thus the reducedness test refers to the actual geometric fiber even though the trait algebra is a normal domain.

* `incidence_branch_iff_nonreduced` identifies the dual-number predicate with failure of `AlgebraicGeometry.IsReduced` for the scheme pullback itself.
* `nonreduced_iff_drop` identifies this condition with strict loss of geometric points.
* `monodromy_of_nonreduced` takes nonreducedness as input and gives a swap on both permutation sets. The shape, rank, positivity and height conditions remain as above.

The module built with `lean -j1 -DwarningAsError=true -o .lake/three-plane/ThreeGlobal/Reduced.olean ThreeGlobal/Reduced.lean` using the same local path. The following additional consumer checked the two endpoint statements and obtained only the three standard axioms for all five declarations.

```lean
import ThreeGlobal.Reduced
open ThreePlane.Bridge
#check incidence_branch_iff_nonreduced
#check monodromy_of_nonreduced
#print axioms FiberAlgebra.not_branch_iff_reduced
#print axioms chart_not_branch_iff_reduced
#print axioms incidence_branch_iff_nonreduced
#print axioms nonreduced_iff_drop
#print axioms monodromy_of_nonreduced
```

## A full-cell test with arbitrarily many fixed sheets

This is an independent mathematical calculation. Only the partition check `auditShape` above is formalized for this family. I started with the forced-line example and then compared it with the [degree-two review](ThreePassageAudit.md) and the [degree-three slice](ThreeControls/double-and-simple.md). Here the height-one condition can be checked in the original polynomial ring for every $r\ge2$.

Take $\mathrm{Gr}(3,2r+1)$ and five full flags with partitions
$$
(2r-2,0,0), \qquad (r-1,0,0)\ \text{four times}.
$$
The first condition requires containing a line $\ell$. The other four require meeting the respective $r$-steps. The remaining rank bounds are automatic, including over local test rings, since the quotients for steps two and three have ranks one and zero. The area is $6r-6=3m$.

**Independent cell coordinates.** Work over the parameter field $F$. Write $\ell=\langle(1,t)\rangle$ and use the quotient map $(z,w)\mapsto w-tz$ to identify $V/\ell$ with $F^{2r}$. Split these $2r$ coordinates into two blocks of size $r$. The first $r$ columns of each other flag give projected matrices $\begin{pmatrix}P_i\\Q_i\end{pmatrix}$. The determinant of $P_i$ is generically nonzero. One can arrange its first column to be $e_r$ and the others to be $e_1,\ldots,e_{r-1}$. The bottom block $Q_i$ consists of $r^2$ independent strict lower variables up to a translation in column one depending on $t$. Thus on this open one can replace these variables by the entries of $M_i=Q_iP_i^{-1}$, keeping every unused variable free. The four projected steps are graphs of four independent matrices.

Assume $M_2-M_1$ invertible. Decompose the quotient as the direct sum of graphs one and two, identifying each with its first $r$ coordinates. For $i=3,4$, put
$$
D_i=(M_2-M_1)^{-1}(M_i-M_1),\qquad C_i=D_i(I-D_i)^{-1}.
$$
On the open where the inverses exist, the remaining steps become graphs of $C_i$ in this new splitting. Indeed the first two graph parameters of a vector $(v,M_i v)$ are $(I-D_i)v$ and $D_i v$. The inverse change is
$$
M_i=(M_1+M_2 C_i)(I+C_i)^{-1}.
$$
Take $C_3$ invertible and replace $C_4$ by $A=C_3^{-1}C_4$. Thus $A$ has $r^2$ free entries. The image of $H$ in $V/\ell$ must equal $\alpha\oplus C_3\alpha$ for a line $\alpha$ in the first summand, since it meets both summands and the third graph. The fourth condition is exactly $A\alpha\subseteq\alpha$. The inverse image of each such plane determines a unique $H$.

**A single relation on the full base.** Restrict to matrices for which $B=[e_1,Ae_1,\ldots,A^{r-1}e_1]$ is invertible. Coordinates on this open are the entries of $B$ after its fixed first column and the coefficients of a monic degree-$r$ polynomial $p$. The inverse map sends these data to $A=B\,\mathrm{Comp}(p)B^{-1}$, where the companion matrix is multiplication by $Y$ modulo $p$ in increasing powers of $Y$. This is a reversible change, since $p$ is the characteristic polynomial and the powers of $A$ recover $B$.

Specialize only the polynomial coordinates via $p(Y)=(Y-u)^2q(Y)$ for a free $u$ and a monic polynomial $q$ of degree $r-2$ with independent coefficients. Take $q$ squarefree with $q(u)\ne0$. When $r=2$, $q=1$. All opens above meet this family. For example take $M_1=0$, $M_2=I$, $C_3=I$, $B=I$, $u=2$, and use distinct integers at least three for the roots of $q$. In particular $I+C_4$ is invertible. Because $\gcd(p,p')=Y-u$, the coefficients of $p$ recover $u$ and then $q$ rationally. The evaluated coordinates therefore have transcendence degree exactly one less than the full cell dimension. The kernel in the original cell ring is prime of height one. Use the algebraic closure of this specialization field for $L$.

**Counting and testing a vertical tangent.** The independent monic polynomial generically has $r$ distinct roots. For any root $a$ the companion eigenspace is generated by $p(Y)/(Y-a)$ modulo $p$. This follows by cancelling $Y-a$ in the polynomial ring. The specialized polynomial gives $r-1$ distinct eigenlines. The two counts are precisely $r$ and $r-1$ on the original solution sets.

At the double root, both $a=u$ and $a=u+\epsilon$ are roots of the *same* $p$ over $L[\epsilon]/(\epsilon^2)$. The corresponding quotient polynomials are monic of degree $r-1$, and their coefficients of $Y^{r-2}$ differ by $\epsilon$. Their lines are distinct direct summands with the same reduction. Applying $B$, taking $\alpha\oplus C_3\alpha$ and pulling back along the quotient by $\ell$ gives distinct rank-three summands over this ring. Each contains the forced line and a vector with nonzero reduction from each of the four required flag steps. Such a vector extends to a basis of the summand, so the required maximal minors vanish. These lifts satisfy the intrinsic `Branch` test directly.

The same computation also checks the generic group independently. Adjoin $r$ algebraically independent roots over the field of the remaining parameters. Their elementary symmetric functions are independent because the roots are algebraic over them. They can serve as the coefficients of $p$ up to signs. All permutations of the roots act on the splitting field fixing these coefficients and extend to an algebraic closure. The eigenlines give the same permutation set. This family realizes a swap fixing $r-2$ other sheets in every degree $r\ge2$. The analogous rank-two test takes four $(r-1,0)$ on $\mathrm{Gr}(2,2r)$, omits the forced line, and starts with four graphs directly.

This calculation establishes nonvacuity for an infinite family. The general existence of a branch for all higher-degree shapes is a separate problem.
