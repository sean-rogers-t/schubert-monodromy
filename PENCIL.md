# One moving input suffices

**Main Lean statement** [Schubert.Special.one_input](Schubert/PenTheorem.lean). The first block of [Guide.lean](Guide.lean) prints the statement and its definitions. For the shortest route through the proof, start with [Special.pencil](Schubert/PenMain.lean) and [PencilTheorem](Schubert/PenProjection.lean).

## The theorem

Let $V=\mathbb C^k\oplus\mathbb C^m$, with $k,m\ge 1$. Take an ordered list of integers $1\le a_j\le m$ with $\sum_j a_j=km$, and put $h_j=m+1-a_j$. The solutions for a tuple of $h_j$-planes $K_j\subset V$ are the $k$-planes $H$ satisfying
$$
H\cap K_j\ne 0\qquad\text{for every }j.
$$
Write $d=\int_{\mathrm{Gr}(k,k+m)}\prod_j\sigma_{a_j}$, using the integral presentation in [Special.schubert](Schubert/SpecialSchubert.lean). This is positive.

**Choose any index $i$.** Fix general $K_j$ for $j\ne i$. Then choose a general pair of nested subspaces $A\subset M$ of dimensions $h_i-1$ and $h_i+1$. The pencil consists of all
$$
A\subsetneq K_i\subsetneq M.
$$
Equivalently $K_i/A$ is a line in $M/A$. In particular, $a_i=m$ gives $A=0$ and a moving line in a two-dimensional space. No maximal condition is removed.

Let $C$ be this pencil and $Y$ the incidence of a member of $C$ and an actual solution plane. Let $\pi:Y\to C$ forget the solution. The checked conclusions are as follows.

* $C$ is homeomorphic to the one-point compactification of $\mathbb C$. The whole incidence $Y$ is compact and path connected. Its projection is proper and surjective.
* There is a finite set $D$ of branch values. Over $C\setminus D$, the projection is a covering of degree $d$. **Every permutation of the solution planes at any base point is realized by a loop in this same punctured pencil.** In particular, varying $K_i$ through the full transverse part of its Grassmannian also suffices.
* Above each $b\in D$ there are exactly $d-1$ distinct solution planes. Exactly one point has local form $s\mapsto s^2$. Every other point has local form $s\mapsto s$. The forms use an affine parameter of the pencil and analytic matrix entries of the solution plane. At the ramified point one graph entry recovers $s$ analytically. In every neighborhood of $b$ one can find a loop of ordinary members acting by a transposition.
* The unique ramified solution is precisely the nonregular one. The fiber algebra there is the algebra of dual numbers, of length two. The total length-weighted degree of the determinantal intersection is $d$ at **every** member.
* $D$ is nonempty exactly when $d>1$. In degree one $\pi$ is a homeomorphism. Writing $s$ for the number of conditions, $d=1$ exactly when $s\le k+1$ or $k\le 1+\#\{j:a_j=m\}$.

The theorem concerns a general pencil for each chosen index. Its quantifiers allow the good flags to depend on the fixed inputs.

## Where the quantifiers live

[PenFlagData](Schubert/PenFlagData.lean) stores actual subspaces. [PenMemberBasic](Schubert/PenMemberBasic.lean) checks that the finite parameters and infinity give every strict intermediate plane exactly once. [PenTotal](Schubert/PenTotal.lean) defines $Y$ in the product topology. No marked line or frame belongs to its points.

[PenZariski](Schubert/PenZariski.lean) compares the local polynomial test in adapted frames with the test on **all** independent full-rank matrix representatives subject to range inclusion. [PenScheme](Schubert/PenScheme.lean) realizes each such open on flags as the inverse image of an open in the ambient product of Grassmannian schemes. [General](Schubert/PenMain.lean) includes nonemptiness and intersection with every nonempty matrix-open set.

[PenFixed](Schubert/PenFixed.lean) proves that projecting to the stationary tuple is open. At a representative, hold the two matrices for the bounds fixed and restrict the polynomial test. Conversely one can freeze the stationary matrices. [InOrder](Schubert/PenOrder.lean) uses this to obtain a dense open of stationary tuples, then a dense open depending only on the bounds for each chosen tuple. The auxiliary coordinates in the second open have no effect. This proves the order of choices in the theorem.

## Why one pencil gets the full group

Restricting a covering to a curve can shrink its monodromy. The proof has two ingredients specific to this family.

1. **A swap in the chosen direction.** At the generic fold the left relation of the frame differential has nonzero support on every input. [PenNormal](Schubert/PenNormal.lean) tests a lower entry of the first column of input $i$. This direction survives even when there are no tail columns. [PenShift](Schubert/PenShift.lean) chooses a transverse rational direction and offset after the open conditions on the family have been imposed. [PenNear](Schubert/PenNear.lean) gives arbitrarily small loops swapping two solutions and fixing the other $d-2$.
2. **Conjugation within the family.** [PenFamily](Schubert/PenFamily.lean) removes a finite set of parameters on each affine line. Squarefree reduction, control of the leading coefficient, and the inverse function theorem label the excluded points locally. These can include extra transverse points. [PenTopo](Schubert/PenTopo.lean) moves the punctures by homeomorphisms, and [PenMotion](Schubert/PenMotion.lean) transports loops inside individual lines. If $e$ is transport along a path, a vertical permutation $\tau$ gives another vertical permutation $\tau'$ with $e\tau=\tau'e$. The earlier full action supplies all conjugating permutations in the total family. All conjugates of a transposition therefore occur in the vertical action, giving $S_d$. [PenVertical](Schubert/PenVertical.lean) carries this to each line in the chosen family.

The proof then returns to the whole transverse pencil. Adding back ordinary points preserves each realizing loop and its lifts. [PenActual](Schubert/PenActual.lean) identifies the fibers and changes the base point by a path. [PenProjection](Schubert/PenProjection.lean) identifies the resulting covering with the restriction of $\pi$. [PenSlice](Schubert/PenSlice.lean) and [PenSliceRange](Schubert/PenSliceRange.lean) do the same for the open in the moving Grassmannian. These arguments require no claim that the pencil induces a surjection on fundamental groups.

## Why the local power is exactly two

A double fiber alone does not tell us that the source curve is smooth. The following steps rule out both tangency and additional local branches.

**Every parameter.** [PenAvoid](Schubert/PenAvoid.lean) eliminates failure equations using a prime avoiding the nonzero parameter polynomials. A failure over its fraction field would be a failure for independent coefficients. [PenAvoidBranch](Schubert/PenAvoidBranch.lean) controls every finite member and separately requires the chosen infinity to be transverse. [PenSimpleGeneric](Schubert/PenSimpleGeneric.lean) differentiates the lift equation, retaining the derivative of the parameter. With frame map $F$ and pencil velocity $V$, this gives
$$
DF_z(\partial z)=u+(\partial t)V
$$
for arbitrary $u$. Thus the augmented differential is onto. If $V$ were in the image at a critical point, the differential itself would be onto. [PenAvoidDifferential](Schubert/PenAvoidDifferential.lean) covers every required pivot, transforming both the point and the velocity.

**The exponent.** [PenLocalIFT](Schubert/PenLocalIFT.lean) adds one coordinate detecting the kernel line to the equations $F(z)-tV$. The resulting map has invertible derivative. The parameter on the resulting smooth curve has zero first derivative at the critical point. Finiteness rules out a constant germ. [PenLocalNormal](Schubert/PenLocalNormal.lean) extracts an analytic root of the unit to give $t-b=s^n$ with $n\ge2$. [PenSolutions](Schubert/PenSolutions.lean) uses the unique intersection lines to distinguish the corresponding solution planes. For any sufficiently small nonzero $s$, multiplying $s$ by the $n$ roots of unity produces $n$ distinct planes over one member. There are also $d-2$ distinct ordinary companions, and every fiber has at most $d$ distinct planes. Thus $n+(d-2)\le d$. [PenCount](Schubert/PenCount.lean) forces $n=2$. [PenExhaust](Schubert/PenExhaust.lean) proves exhaustion, also at the central member.

**Actual open charts.** [PenDisk](Schubert/PenDisk.lean) gives openness inside the whole incidence. [PenGraph](Schubert/PenGraph.lean) shows the tangent of the ramified lift has a nonzero graph entry. Otherwise the exact expansion of the frame map would place an entire affine line in a finite fiber. Inverting that entry gives the unmarked inverse coordinate. [PenAnalyticRegular](Schubert/PenAnalyticRegular.lean) handles the ordinary points, including companions of a ramified point. [PenRecenter](Schubert/PenRecenter.lean) exchanges the two distinguished columns to bring infinity into an affine chart. [PenHolomorphic](Schubert/PenHolomorphic.lean) and [PenChecks](Schubert/PenChecks.lean) prove the two powers apply exactly at the intrinsic regular and nonregular points.

**Global checks.** A polynomial bounds the finite exceptional set. In [PenBad](Schubert/PenBad.lean) an empty exceptional set in degree greater than one would make all the affine loops act trivially by contractibility of $\mathbb C$, contradicting the already established action. [PenProper](Schubert/PenProper.lean) and [PenConnected](Schubert/PenConnected.lean) use the local charts to pass from the ordinary covering to the entire incidence. In particular a path starting at a ramified solution can move into the ordinary locus. Over that locus the action is transitive.

**Scheme fibers.** [PenProperties](Schubert/PenProperties.lean) connects the unique failure of local invertibility with the critical solution of [SimpleInput](Schubert/ClosedDouble.lean). On the finite locus the marked fiber maps by a closed immersion into the solution Grassmannian. [IntersectionScheme](Schubert/IntersectionScheme.lean) checks the unmarked determinantal equations on local test rings, including nilpotents. [IntersectionSimple](Schubert/IntersectionSimple.lean) counts the special fiber with its length-two contribution.

## Independent controls

[checks/Endpoints.lean](checks/Endpoints.lean) is a standalone test of the exported theorem. Given any permutation of the actual solution subspaces, it recovers **one common loop** and a continuous path for each solution over that loop. It checks equality of the underlying subspaces at both ends. Run `lake env lean checks/Endpoints.lean` after building the project.

The five local reviews cover the [statement and its quantifiers](docs/PenAuditStatement.md), [transport](docs/PenAuditMotion.md), [family and elimination](docs/PenAuditFamily.md), [local analysis](docs/PenAuditLocal.md) and [the larger slice](docs/PenAuditSlice.md). They report mathematical and Lean checks performed during development. They are internal reviews. The fixed Lean boundary tests in [PenChecks](Schubert/PenChecks.lean) exercise a nontrivial moving maximal condition and an all-maximal degree-one problem.

[checks/pencil.py](checks/pencil.py) gives a separate exact calculation. For $(k,m)=(3,2)$ and $(2,1,1,1,1)$ move the first, maximal, input $\ell=\langle(s,t,0,0,0)\rangle$. In the dual four-space $\ell^\perp$, each of the four fixed conditions is linear in the Plücker coordinates of $H^\perp$. Eliminating these equations without dividing by either $s$ or $t$ reduces the Klein quadric to
$$
-t^2(s+t)u^2+(3t^2-s^2)uv+(s-t)v^2=0.
$$
The degree is two by the Pieri rule. The initial two-box row fills the top row of the $3\times 2$ rectangle, and the two remaining rows can be filled by four one-box steps in exactly two orders. The discriminant is $s^4-2s^2t^2+5t^4$. The determinant of the polar pairing of the four constraint rows independently gives the same quartic. It has four simple zeros, none at $s=0$. This checks a moving maximal pencil by equations independent of the proof.

For four lines in projective three-space the same script checks a pencil with two simple branch values and a special pencil with equation $v(tu-sv)=0$. Near $s=u=1$ the latter gives two sections $v=0$ and $v=t$. The central fiber has length two but the sheets do not swap. This illustrates the precise error in trying to infer the pencil theorem purely from the scheme length.

## Scope

The global monodromy and degree computations are prior project results. The pencil restriction, simultaneous branch analysis and ordered generality are deductions in this formalization. No assertion of publication priority is made.

The topological action here is Mathlib's fundamental-group action on the actual complex solution cover. The local analytic claims are expressed in explicit coordinates. The project does not separately construct an algebraic curve over the projective-line scheme, compare topological and étale monodromy, or identify the integral Schubert presentation with a separately formalized Chow or singular cohomology ring. These are distinct comparison questions.

For the checked statements and verification commands see [the formalization guide](FORMALIZATION.md) and [verification-pencil.txt](verification-history/verification-pencil.txt).
