# One double solution and a distinct simple solution

This is a characteristic-zero control of the multiplicity argument. Both earlier Lean existence tests have a single point of support. Here the other sheet is visible. The test is supplementary and does not enter the universal proof.

## Incidence

On $\operatorname{Gr}(3,7)$ take $(4,0,0)$ once and $(2,0,0)$ four times. The area is $4+4\cdot2=12=3\cdot4$. Write $V=L\oplus A\oplus B$ with $L$ a line and $A,B$ copies of a three-dimensional vector space in matched bases. The first input requires $L\subseteq H$. The other four require meeting $A,B,\operatorname{graph}(I),\operatorname{graph}(T_s)$, respectively, in positive dimension, where
$$
T_s=\begin{pmatrix}1&1&0\\s&1&0\\0&0&3\end{pmatrix}.
$$
Choose arbitrary full flag completions. Rows two and three impose only automatic rank bounds.

Over a field, $H/L$ meets both summands of $A\oplus B$ and is their direct sum of two lines. Meeting the identity graph forces these lines to agree under the matched bases. Meeting the fourth step means the resulting line $[x:y:z]$ is an eigenline of $T_s$. The equations from the exterior product are
$$
s x^2-y^2=0,\qquad (2x-y)z=0,\qquad (2y-sx)z=0.
$$
In particular $(4-s)xz=0$. Work on the open $4-s\ne0$. At a geometric point $x$ or $z$ must be nonzero, and never both. These two opens cover the full scheme because they cover its geometric points.

On $x\ne0$ normalize $x=1$. Then $y^2=s$, and $2-y$ is a unit since $(2-y)(2+y)=4-s$. Thus $z=0$. On $z\ne0$ normalize $z=1$. The last two relations give $x=y=0$. To ensure no nilpotents were lost by the eigenline description, one can argue over arbitrary local rings. The incidence with the fixed line forces literal containment by invertibility of a rank-size pivot. The two summand intersections are free kernel lines by the same argument, and reduce to a basis of $H/L$ at each point. Projection on each summand now identifies the incidence with the identity graph as equality of the two lines, and the last incidence as the exterior product equation. These are equalities of functors on local rings.

The independent [polynomial check](double_and_simple.py) uses the original graph coordinates and all 36 minors, before imposing any eigenline reduction. The quotient by $L$ has six rows and gives twenty minors. Each of the other quotients has four rows and gives four minors. The two charts take pivot rows $(L,A_1,B_1)$ and $(L,A_3,B_3)$. For each, reduced Gröbner bases in the twelve free graph entries compare the actual ideal with the predicted one. The comparison runs both at $s=0$ and over $\mathbb Q[s,u]/(u(4-s)-1)$. See [exact output](double_and_simple.txt).

## Interpretation

Over $\mathbb C$ the special algebra is $\mathbb C[y]/(y^2)\times\mathbb C$. A small loop around $s=0$ swaps the two roots of $y^2=s$ and fixes the other sheet. Unramified and ramified points really do coexist.

Projecting the algebra onto its dual-number factor would preserve a nonzero tangent while omitting the simple point. This is precisely why a closed-immersion comparison counts the points of the **supplied model**. One must separately justify that this is the required cover. This one-parameter restriction splits as a union of two components. It does not itself satisfy the domain hypothesis on the total cover used by `swap_of_closed_chart`, and its one swap alone does not imply full symmetry on three letters.
