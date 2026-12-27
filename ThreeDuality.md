# Grassmannian duality, ramification and ordered pairs

**Internal proof and audit, 26–27 December 2026.** [Independent review](docs/UniformAudit.md) · [Lean statements](ThreeGlobal.lean) · [Expanded tests](checks/ThreeGlobalGuide.lean) · [Verification scope](three-global-evidence/verification.txt)

## The result

Let \(K\) be algebraically closed of characteristic zero, \(V=K^n\), and \(n=k+m\).
Choose a finite family of partitions \(\lambda^i\) in the \(k\times m\) rectangle, padded with zero rows, with \(\sum_i|\lambda^i|=km\).
For independent complete flags \(F^i_\bullet\), the solutions are the \(k\)-planes \(H\) satisfying

\[
  \dim(H\cap F^i_{p_{ij}})\ge j,\qquad
  p_{ij}=m+j-\lambda^i_j,\qquad 1\le j\le k .
\]

Work over the product of the big cells of the flag varieties. Write \(F\) for its rational function field, \(\Omega\) for an algebraic closure, \(d>0\) for the number of distinct geometric generic solutions and \(G\) for the image of \(\operatorname{Aut}_F(\Omega)\) on them. The same action is obtained on \(\Omega\)-valued lifts of the generic point to the closed, unmarked incidence scheme. The entries, inequalities, lifts and actions are spelled out in the [consumer checks](checks/ThreeGlobalGuide.lean).

**Small dimension or codimension.** If \(\min(k,n-k)\le 3\), then \(G=S_d\). No transitivity assumption is needed. See `ThreePlane.Place.schubert_symmetric_min`.

**Every rank.** The following conditions are equivalent.

1. \(G=S_d\).
2. \(G\) is transitive on ordered pairs of distinct solutions.
3. At every geometric generic point of a divisor of the flag cell, the number \(r\) of distinct solutions satisfies \(d-r\le 1\).

For \(d=1\) the ordered-pair statement is vacuous. The corresponding Lean theorems are `symmetric_iff_twice`, `incidence_symmetric_iff_twice` and `symmetric_iff_loss_bound`. In particular, finding even a single divisorial fiber with two double points certifies failure of full symmetry.

This answers the Grassmannian case of the dichotomy in [Sottile and Yahl, §6.4, Conjecture 18](https://doi.org/10.1016/j.exmath.2025.125731) ([preprint, Conjecture 24](https://arxiv.org/pdf/2108.07905#page=30)) in the geometric characteristic-zero setting. The general conjecture has a wider scope. This proof does not treat arbitrary flag manifolds, arithmetic monodromy over nonclosed constants or one-input pencils.

## Transposition and the actual generic flags

Write \(J\) for the reversing permutation matrix. Use the nondegenerate form \(x^tJy\) to identify \(V^*\) with \(V\), and put \(F^\vee_u=(F_{n-u})^\perp\). If \(r(t)=\dim(H\cap F_t)\) and \(s(u)=\dim(H^\perp\cap F^\vee_u)\), taking the annihilator of the sum gives
\[
   s(n-t)+t=m+r(t).
\]
In the transposed diagram the length of row \(l\) is \(\lambda^\top_l=\#\{j:\lambda_j\ge l\}\).
For \(j=\lambda^\top_l>0\), one has \(p_j\le m+j-l\), so \(r(m+j-l)\ge j\). The dimension identity gives \(s(k+l-j)\ge l\). If \(j=0\), nonnegativity of \(r\) suffices. Apply the same argument to the transpose to reverse the implication. Counting boxes gives equal areas, and transposing twice returns every padded row. [Partition proof](ThreeGlobal/DualPartition.lean) · [Annihilators](ThreeGlobal/DualPairing.lean) · [Incidence](ThreeGlobal/DualSolutions.lean)

On a lower unitriangular flag matrix the dual flag has matrix
\[
  \gamma(g)=J(g^{-1})^tJ .
\]
The determinant is one, so the adjugate gives polynomial coordinates. This involution acts on the polynomial ring and its fraction field. Choose a lift \(e\) to \(\Omega\). The map on solutions for the **original** generic tuple is \(D(H)=e^{-1}(H^\perp)\). For \(\sigma\in\operatorname{Aut}_F(\Omega)\),
\[
 D(\sigma H)=(e^{-1}\sigma e)D(H).
\]
No involutivity of \(e\) is assumed. Transport through the natural bijection with incidence lifts gives the same twist on the scheme points. The action transfer works over any field and requires only the rectangle, monotonicity and bounds. It preserves degree, positivity and the corresponding divisorial inertia, moving the center by \(\gamma\). [Chart](ThreeGlobal/DualChart.lean) · [Field lift](ThreeGlobal/DualField.lean) · [Both actions](ThreeGlobal/DualActions.lean) · [Inertia](ThreeGlobal/DualInertia.lean)

If \(k\le 3\), use the [earlier theorem](ThreeInfinity.md). Otherwise \(m\le 3\) and the transposed problem satisfies that theorem. Conjugating the actions proves the desired result.

## What happens along any divisor

Take a field-valued flag tuple with prime evaluation kernel of height one, over an algebraically closed extension \(L/K\). At each solution every marked intersection has dimension exactly \(j\). Indeed, an excess at \(p_j\) requires at least two earlier jumps compared with the prescribed sequence. The [dimension bound](ThreePlane/FullFlags.lean) excludes this at height one. [Finiteness and normality](ThreeGlobal/DualFinite.lean) give a finite free chart over the base DVR.

**Local lengths.** The entire geometric fiber is isomorphic over \(L\) to the spectrum of
\[
  \big(L[\epsilon]/(\epsilon^2)\big)^{d-r}\ \times\ L^{2r-d},
  \qquad r\le d\le 2r .
\]
Here a superscript denotes a product of copies. Thus each point is simple or double. This is a statement about the actual scheme, retaining its nilpotents. The same model for the dual fiber gives an isomorphism over \(L\), without specifying a correspondence of individual points. See [the scheme theorem](ThreeGlobal/MovingDivisor.lean).

The difficult step is excluding a second lift of a nonzero tangent vector. Over a sufficiently large algebraically closed field, the [contact argument](ThreeGlobal/MovingContact.lean) turns such a lift into a line of frame tuples \(g(t)\). The common conormal keeps one solution nontransverse and a second solution moves with a pivot entry changing by \(tc\), \(c\ne0\). Nontransversality forces a polynomial dependence among the moving frame entries. Every relation specializes at \(t=0\), so their prime kernel lies in the original prime. At height one the kernels coincide. The original finite solution problem therefore transports to the moving tuple. Each pivot entry of each solution is algebraic over the moving coordinate field because it has a finite orbit. Yet \(tc\) cannot be algebraic there. Clearing denominators in a relation with nonzero constant term would make that term vanish on specialization, contradicting equality of the two kernels. The [line lemma](ThreeGlobal/MovingLine.lean) gives the contradiction. [Descent](ThreeGlobal/MovingDescent.lean) and [local algebra](ThreeGlobal/MovingAlgebra.lean) recover the full product over the original field.

**Inertia.** For a fixed reduction, the specialization fibers are precisely the inertia orbits. [Trace weights](ThreeGlobal/MovingWeights.lean) give their sizes. Every nonidentity permutation in this inertia image exchanges *all* the double pairs together. To see why, compare two differences of sheets with positive valuations in a common DVR. Raise them to coprime positive powers \(i,j\) agreeing up to a unit. A swap on just the first would force \(i\) even after cancellation and reduction. An element moving the second exists by the orbit assertion and would then force \(j\) even. This contradicts coprimality. [Synchronization](ThreeGlobal/MovingSync.lean) · [Permutation formulas](ThreeGlobal/MovingType.lean) · [Parity](ThreeGlobal/Parity.lean)

A fixed center can have several choices of reduction. The statement about the single nonidentity permutation refers to one such choice. Across all centers the geometric action lies in \(A_d\) exactly when every loss \(d-r\) is even. There is a nonreduced divisorial fiber exactly when \(d>1\), by the [inertia density argument](ThreeInfinity.md) and transitivity. If every loss is at most one, the action is transitive and generated by transpositions, hence symmetric.

## Why double transitivity bounds the loss

Suppose two distinct geometric solutions ramify on the same divisor. Let \(R\) denote its DVR and \(S\) a finite free incidence algebra there. The local ring \(T\) at the ordered pair in \(S\otimes_R S\) has dimension at most one. If the generic action is doubly transitive, \(T\) is a domain. Indeed, all distinct generic pairs have the same evaluation kernel. A difference between the two copies of a function distinguishes the chosen special points, so it is a unit in \(T\) and kills the diagonal contribution. Flatness prevents extra vertical components. This [argument](ThreeGlobal/PairDomain.lean) does not require the off-diagonal open to be finite.

Each of the two ramified points has a nonzero tangent. Separability of its residue field supplies a function vanishing at the point with nonzero first derivative. On the pair, varying the first point alone or the second alone gives two homomorphisms into dual numbers. One detects the first function and kills the second. The other does the reverse. Consequently the two functions are incomparable under divisibility in \(T\), even if the points have the same underlying residue prime. [Jet detection](ThreeGlobal/PairJet.lean) · [Incomparability](ThreeGlobal/PairObstruction.lean)

To contradict this, adjoin independent frames at every flag step and work at the generic point of the frame fiber. The new local ring is \(T[u]_{\mathfrak m_T[u]}\). It remains a domain of dimension at most one. If any two original elements become comparable there, clearing a denominator and taking a coefficient outside the maximal ideal shows that they were already comparable in \(T\). [Frame extension](ThreeGlobal/PairGauss.lean)

The framed flags are chains of independent arrow matrices on an open set. A solution gives subspaces along each arm, preserved by all arrows. At step \(t\) assign dimension \(\#\{j:p_{ij}\le t\}\). At marks take the intersection with the central solution and between marks propagate the preceding space. An unmarked intersection may jump. Over local test rings the pivot of the expected rank is a unit. The [split matrix decomposition](ThreeGlobal/PairMarked.lean) proves that a subspace in the kernel has to be the entire kernel at a mark and forces the next minors to vanish. Conversely an adapted basis produces the chain. [Uniqueness](ThreeGlobal/PairFiltration.lean) and the [natural equivalence of pointed tests](ThreeGlobal/PairFramed.lean) retain the original scheme over nonreduced rings.

Choose a common complement at each vertex. Write the second subspace as the graph of \(Y_v\) over the first. An arrow preserving the first has blocks \(\left(\begin{smallmatrix} U&B\\0&W\end{smallmatrix}\right)\). Preserving the second gives
\[
 WY_s=Y_t(U+BY_s).
\]
Change variables to \(U'=U+BY_s\). Pivot on a minor of \(Y_v\) of its rank at the chosen pair. Invertible row and column operations put \(Y_v\) into \(\operatorname{diag}(1,Z_v)\) with \(Z_v\) vanishing at the pair. The ranks can increase nearby, so it is essential to retain the variables \(Z_v\). Change the free arrow coordinates by the corresponding basis changes. Three block equations now solve for free coordinates, leaving only
\[
 W_{22}Z_s=Z_t U'_{22}.
\]
This is [the centered chart](ThreeGlobal/PairBlocksRank.lean). The [local-ring comparison](ThreeGlobal/PairBlocksYoneda.lean) follows by naturality of the lift equivalences.

The result is a localization of \(A[z]/(\ell(z))\) at a prime containing all \(z\), with \(A\) a polynomial algebra in free coordinates and \(\ell\) homogeneous linear forms. If the ideal of the \(z\)'s is zero in the local domain, the local ring is a localization of the regular coefficient ring. Otherwise its quotient is a zero-dimensional local domain, hence the localized coefficient ring is a field. Ordinary linear elimination then gives a localization of a polynomial ring over that field. In either case a local domain of dimension at most one here is principal. [Zero-section lemma](ThreeGlobal/PairSection.lean)

This contradicts incomparability, proving [the loss bound](ThreeGlobal/PairRigidity.lean). The inertia argument above finishes the equivalence. The converse from full symmetry to double transitivity is immediate.

## Prior work, audit and next question

* Annihilator duality and the ordered-pair viewpoint are classical. [Sottile and White](https://arxiv.org/pdf/1312.5987) prove double transitivity for special problems and for three-planes. [Derksen, Schofield and Weyman](https://arxiv.org/pdf/math/0507393) develop the general framework of quiver subrepresentations. The present proof uses the centered pair chart to deduce a restriction on simultaneous ramification. This note makes no priority claim.
* The earlier small-rank proof uses the dimension bound to force uniqueness of a critical solution. That argument no longer forces uniqueness when both sides of the rectangle are at least four. The moving-line argument still bounds **each** length. The ordered-pair domain argument addresses **how many** double points can occur.
* [Vakil's examples](https://math.stanford.edu/~vakil/files/si2.pdf#page=18) illustrate why a rank-free unconditional symmetry theorem is impossible. Four general \(b\)-planes in \(2b\)-space meeting a \(2a\)-plane in dimension at least \(a\) give the action of \(S_b\) on \(a\)-subsets. For \(a=2,b=4\) this preserves complementary pairs. For \(a=2,b=5\) the action is primitive, but pairs of subsets can intersect or be disjoint. Primitivity alone would be too weak.
* The independent checks expand both actions, positive degree, the actual geometric fiber as an \(L\)-scheme, and the ordered-pair quantifiers. During integration a local notation in the auxiliary ordered-pair test generated a placeholder in the positivity binder. Writing the full plane type eliminated it. The guide now passes with warnings as errors. The kernel and dependency checks cover the imported project declarations. The [clean build](three-global-evidence/verification.txt) also passed. A [separate consumer](checks/ThreeGlobalRaw.lean) checks the unpadded determinantal conditions and the two actions.

**Next question.** Determine from the partitions which intersection dimensions of two generic solutions and their marked subspaces occur. Test whether these data distinguish all ordered-pair orbits. A criterion for a single off-diagonal orbit would now decide full symmetry without computing the entire group. A further problem is to recover the block systems or subset actions when there is more than one orbit. These are proposed directions, outside the proved assertions.
