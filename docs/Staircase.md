# Omitting small conditions in the intersection estimate

Work in the setting of [Profiles](Profiles.md), with positive degree, arbitrary independent flags and characteristic zero. Put $m=n-k$. Number the rows from one. Write
$$
 w(\lambda)=\max_{\lambda_j>0}(\lambda_j+j-1),\qquad w(\varnothing)=0 .
$$
Thus $w\le u$ means containment in the staircase $(u,u-1,\ldots,1)$. There is **no restriction on the number** of such conditions.

**Theorem.** Let $D$ be any set of flags containing every index with $w(\lambda^i)>u$. If two realized distances $b=k-\dim(H\cap P)$ and $b'$ are at least $u$, put $\Delta=|b-b'|$. Then
$$
                 2\Delta^2\ \le\ |D|(\Delta^2-\Delta).
$$
In particular at most two retained flags force all such distances to agree. At most three retained flags force distinct such distances to differ by at least three.

Every nondiagonal pair has distance at least two. Taking $u=2$ and applying the profile classification gives **full symmetric monodromy** for

* two arbitrary conditions together with any number of $\varnothing,(1),(2),(1,1),(2,1)$, in every rank,
* three arbitrary conditions together with the same list of allowed extras if $\min(k,m)\le4$.

This includes the singleton case. With just three flags in total we may take $u=0$ and compare against the diagonal too, giving the larger cutoff $\min(k,m)\le5$.

**Formal status.** The estimate and consequences for the two generic actions are Lean theorems. See [ProfileTrim](../ThreeGlobal/ProfileTrim.lean), [ProfileStair](../ThreeGlobal/ProfileStair.lean), [ProfileIgnore](../ThreeGlobal/ProfileIgnore.lean) and `ThreePlane.Place.schubert_symmetric_staircase` in [ThreeGlobal](../ThreeGlobal.lean). The examples, numerical sharpness discussion and literature comparison below are written mathematics.

## Proof

Use the full flag star of [Profiles §1](Profiles.md). For a pair at distance $b$ let $a$ be its intersection vector and $c$ its exterior vector. Thus $a_0=k-b$ and $c_0=m-b$. In the Euler pairing $\langle a,c\rangle=0$ separate the center contribution and the contributions of the individual arms. On a given arm let $j_1<\cdots<j_{k-b}$ be the row indices at which the common part jumps. The ambient step for the $\ell$-th such jump is $p=m+j_\ell-\lambda_{j_\ell}$. At that step $c(p)=p-2j_\ell+\ell$. Summation by parts expresses the arm contribution as
$$
 \sum_\ell (c(p)-c_0)
   =\sum_\ell(b+\ell-j_\ell-\lambda_{j_\ell}).
$$
For a positive part on an omitted arm, $\lambda_{j_\ell}+j_\ell-1\le u\le b$. For a zero part, $j_\ell-\ell\le b$ because only $b$ rows can be missed. Both give nonnegative summands.

Write $\langle\ ,\ \rangle_D$ for the pairing on the center and retained arms. We have proved $\langle a,c\rangle_D\le0$ and likewise for the second pair. To control the **mixed** pairings first arrange a common first solution by transitivity. The intersection from one pair is a subrepresentation of this solution even after setting all its omitted arms to zero, since the arrows point inward. The exterior from the other is a quotient of the complementary representation. Surjectivity of the restricted and projected tangent map in [Profiles §2](Profiles.md) therefore gives $\langle a,c'\rangle_D\ge0$ and $\langle a',c\rangle_D\ge0$.

Since $c-c'=a-a'$, subtraction gives $Q_D(a-a')\le0$. Twice this quadratic form equals $(2-|D|)\Delta^2$ plus the sum of squares of the successive differences on the retained arms. Each arm starts at zero and ends at $\pm\Delta$, so contributes at least $\Delta$ by integrality. Rearrangement proves the theorem. Omission here concerns an inequality. Deleting small conditions from the original enumerative problem would change its dimension.

## Sharpness

* If there are $t\ge2$ different positive distances, the two largest are at least $2(t-1)$ by spacing. At least three flags must have $w\ge2t-1$ by the estimate. Four copies of $(t^t)$ on $\mathrm{Gr}(2t,4t)$ attain equality by the eigenline construction in [Profiles §1](Profiles.md). In particular four arbitrary flags can already fail at $\min(k,m)=4$.
* In $\mathrm{Gr}(5,10)$ take $(4,3,1),(4,2,1,1),(3,2,2,1),(1)$. The top degree is four. Disjoint solutions exist by [Disjoint](Disjoint.md). For an intersection of dimension three use jump sets $125,145,345,345$ in the notation of [Profiles §3](Profiles.md). The contributions $\sum_\ell(\lambda_{j_\ell}+j_\ell-\ell-2)$ are $3,3,3,0$, totaling nine as required. The two test products are respectively $(2,2),(2),\varnothing,\varnothing$ in the $3\times2$ box and $\varnothing,(1,1),(2,2),\varnothing$ in the $2\times3$ box. Each has degree one. Thus three arbitrary conditions and one box already admit two positive distances at the next size. Reproduce with `python -B checks/schubert_group.py 5 5 4,3,1 4,2,1,1 3,2,2,1 1`.

## Prior work

**The single-profile sign has an earlier formula.** [Sottile and White, Definition 4.4 through Lemma 4.7, especially (4.3), pp. 432–434](https://content.algebraicgeometry.nl/2015-4/2015-4-018.pdf#page=11) fix the intersection dimension $d$ and subsets $S^i$ recording the common jumps. For $j\in S^i$ the contribution on the left of (4.3) is
$$
\lambda_j^i-(k-d)+|[j]\setminus S^i|
\ \le\ \lambda_j^i+j-1-(k-d).
$$
This is nonpositive for a partition contained in the $u$-staircase and $k-d\ge u$. This observation follows immediately in their reduced setting. Their dimension filter treats one stratum at a time. The mixed inequalities comparing two realized profiles after omission, hence the gap and exception counts, are the further steps in the project.

**Related families and status of the claims.**

* [Sottile–White, Theorems 5.1 and 5.2, pp. 435–436](https://content.algebraicgeometry.nl/2015-4/2015-4-018.pdf#page=14) prove double transitivity for all special problems, meaning all one-row conditions of arbitrary length, and all problems on $\mathrm{Gr}(3,n)$. The one-row theorem and the staircase theorem overlap. Arbitrarily many long rows are permitted in the former, and mixtures including two-row shapes are permitted in the latter. [Their introduction, p. 423](https://content.algebraicgeometry.nl/2015-4/2015-4-018.pdf#page=2), warns of an imprimitive example with two dual special exceptions to otherwise special conditions. The size cutoff on omitted rows matters.
* A *simple* problem in this literature has at most two conditions other than a single box. [Sottile's proposal, §1.3.2, pp. 10–11](https://franksottile.github.io/grants/1501370.pdf#page=11), reports double transitivity with White for simple problems and also for problems with at most one partition having multiple rows. [Notes on Sottile's TAGS 2017 lecture, p. 5](https://math.rice.edu/NewsEvents/Conferences/TAGS2017/NotesTAGS2017/SottileTAGS2017.pdf#page=5), report the alternating lower bound for simple problems with White and Williams.
* I could read the [Sottile–Yahl journal text, §6.4 and bibliography entry 83](https://www.sciencedirect.com/science/article/pii/S0723086925000866). It states the alternating lower bound for all simple problems and marks the Sottile–White–Williams manuscript **in preparation**. The [first preprint, p. 36, reference 83](https://arxiv.org/pdf/2108.07905v1#page=36) agrees. The [second preprint, p. 30](https://arxiv.org/pdf/2108.07905v2#page=30) gives a narrower result with a different attribution. I did not find a public proof of the broad announcement in this search.
* [Liao–Rybnikov, Theorem D and Corollary 7.2, pp. 4 and 19–20](https://arxiv.org/pdf/2506.16561v2#page=19), give at least alternating on $\mathrm{Gr}(d,2n)$ for $n$ single boxes and a complementary condition determined by a fitting partition of $n$ that is neither a hook nor self-transpose. Their proof uses a specialized family to give a subgroup of the general-flags group.

I found no matching statement in these sources for the full $(2,1)$ mixture with the stated exceptions or for the distance-dependent omission estimate. The earlier one-box announcements deserve mention even though a public proof of the general announcement was not located.
