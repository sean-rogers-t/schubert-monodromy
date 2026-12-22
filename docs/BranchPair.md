# Two pencils through one ordinary tuple

This is a direct check of [the formula](../GENUS.md) and of the first sharp comparison. It uses neither the weighted counting argument nor an inference of genericity from one example. Run `python -B checks/branch_pair.py`. The earlier [pencil check](../checks/pencil.py) computes the moving-line case in independent coordinates.

Consider $\operatorname{Gr}(3,\mathbb C^5)$ with input sizes $(2,1,1,1,1)$. Write $a,b,c,d,e$ for an ordered basis. The common tuple consists of the line $\langle b\rangle$ and these four planes, specified by pairs of columns in the stated order.
$$
K_1=(b+d,a+b+e),\quad K_2=(e,a+c),\quad K_3=(c,a+b+d),\quad
K_4=(w,z),\qquad w=b+c+e,\quad z=b+d+e .
$$

## Moving the line

Vary $\ell=\langle sa+tb\rangle$. A solution contains $\ell$ and corresponds to a two-plane in $V/\ell$. The four projected $K_j$ give linear equations on the Klein quadric. The Gram matrix of their representing vectors for the exterior-square pairing is symmetric, with diagonal zero and off-diagonal entries
$$
G_{ij}=\det(sa+tb,K_i,K_j).
$$
The determinant is
$$
s^4-2s^2t^2+5t^4 .
$$
This is squarefree and nonzero at $[0:1]$. If the four vectors were dependent at a parameter, a constant change of basis would make the first vector vanish there. The first row and column would vanish to order at least one and their diagonal entry to order at least two, contradicting squarefreeness. The solution space of the four linear equations is therefore a vector bundle of rank two locally over the base. The determinant of the restricted quadratic form is the displayed Gram determinant up to a unit. Indeed in a local frame beginning with a basis for the kernel of the equations, the Gram determinant of the four covectors for the inverse form is the complementary principal minor of the ambient form divided by its determinant, up to a unit. The ambient form is nondegenerate.

A zero binary quadratic in a fiber would force a determinant zero of order at least two. At every simple determinant zero, local completion of the square gives a smooth ramification point of index two. Thus there are four distinct branch values. The total curve is connected since a disconnected finite double cover with smooth source would have two components of degree one and no branching. Its genus is one.

## Moving a plane

Fix $\ell=\langle b\rangle$ and $K_1,K_2,K_3$. Replace $K_4$ by
$$
\langle w,\lambda z+\mu e\rangle .
$$
These are the intermediate planes between $\langle w\rangle$ and $\langle w,z,e\rangle$. In the quotient by $\ell$ use the basis
$$
A=d,\quad B=a+e,\quad C=e,\quad D=a+c .
$$
The first two projected planes are complementary, with bases $(A,B)$ and $(C,D)$. Meeting both cuts out the Segre quadric of a line in each summand, scheme-theoretically, by setting the two pure Plücker coordinates to zero. The third plane is the graph $A\mapsto D,\ B\mapsto-C-D$. Its incidence condition cuts out the graph of the induced projective isomorphism. Thus the first three conditions parametrize a smooth projective line of solutions
$$
\langle uA+vB,\,-vC+(u-v)D\rangle .
$$
The last plane projects to $\langle-B+2C+D,\lambda A+(\lambda+\mu)C\rangle$. Its columns remain independent. Taking the determinant gives, up to sign,
$$
(\lambda+\mu)u^2-(3\lambda+\mu)uv+\lambda v^2=0.
$$
It is never the zero polynomial in $u,v$. Its discriminant $5\lambda^2+2\lambda\mu+\mu^2$ has two simple projective zeros and is nonzero at $[1:0]$. As above the source is smooth and connected. Its genus is zero.

At the shared tuple the first discriminant at $[0:1]$ and the second at $[1:0]$ both evaluate to $5$ in these coordinates. In particular both are ordinary there. The two general counts from the theorem are attained. The shifted list has a part $3>m$, so $\Delta=d=2$ and the lower bound $g_2-g_1\ge\Delta-1$ is attained with equality.
