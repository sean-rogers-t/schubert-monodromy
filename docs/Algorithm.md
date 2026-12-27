# Computing the permutation action from the input partitions

**Scope.** Ordinary Grassmannian, independent flags, generic problem, characteristic zero. The [full-symmetry criterion](Profiles.md) has its own Lean proof. The calculation below uses the [full classification verified in Lean](ClassificationLean.md). It gives the group **as a permutation group up to relabeling**. It does not compute a polynomial for a solution field, label individual solutions of a numerical instance, or determine the arithmetic group of a specialization.

Two routes give the same answer.

* Starting with the partitions, use only integer arithmetic and products of ordinary Schubert classes. The entire list of solutions need never be constructed.
* Given one solution and the dimensions of its intersections with the remaining solutions, count occurrences in decreasing order of dimension. Even the spacings between distinct dimensions can then be forgotten. This recovers the group abstractly in its action. To recover the actual subgroup on a **given** labeling see [RankTable](RankTable.md).

## 1. Reading an answer

Write $(N,j)$ for $S_N$ acting on the $j$-subsets of $N$ letters, with $1\le j\le N/2$. The output lists these pairs from **innermost to outermost**. The first pair describes the freedom *within* a bottom block. Delete it to obtain the group on the blocks. Each block has an independent copy of that first permutation action.

For instance, four copies of $(2,2)$ on $\operatorname{Gr}(4,8)$ give $(4,2)$ alone. There are six solutions. One has four neighbors meeting it in dimension two and one disjoint neighbor. In contrast, the action $[(2,1),(3,1)]$ also has six points, but in three pairs. Each pair can be interchanged independently, and the three pairs can be permuted arbitrarily.

Run the [calculator](../checks/schubert_group.py) with the row count, the **rectangle width** and one partition per flag.

~~~sh
python -B checks/schubert_group.py 4 4 2,2 2,2 2,2 2,2 --order
python -B checks/schubert_group.py 4 5 4,1 3,1 2,1,1 2,1,1 1,1,1 --order
~~~

~~~python
from checks.schubert_group import classify, from_valencies

g = classify(4, 4, [(2, 2)] * 4)
assert (g.degree, g.levels, g.order) == (6, ((4, 2),), 24)
assert from_valencies([4, 1]) == g
assert from_valencies([1, 4]).order == 48
~~~

For a one-point problem the list of levels is empty and the order is one. In degree zero the code reports no group order, no valencies and no symmetry predicate. The search can be exponential. The order can be enormous even when the list of levels is short. The command line computes it only on request.

## 2. Replacing an auxiliary problem by an ordinary one

Use the inward star and notation of [Primitive, §§1–3](Primitive.md). Ambient dimensions $v$ increase weakly along each arm, so the generic arrows are injective. To ask for a subobject of dimension vector $u$ with central dimension $z$, require $0\le u\le v$ and weak increase of $u$ toward the center. Append the center to each arm, put $w=v_0-z$ and form one partition per arm
$$
       \mu_i=\max_{\ell:\ u_\ell\ge i}(w+u_\ell-v_\ell),
       \qquad 1\le i\le z .
$$
The appended entry contributes zero. A rank bound $u_\ell$ at flag step $v_\ell$ bounds the $i$-th pivot by $v_\ell-u_\ell+i$ whenever $i\le u_\ell$. This proves the formula, including skipped ranks and repeated dimensions. For a fixed central plane $E$ each arm is constructed successively by choosing
$$
 U_\ell/U_{\ell-1}\ \subseteq\ (E\cap F_{v_\ell})/U_{\ell-1}
$$
of dimension $u_\ell-u_{\ell-1}$. These choices always extend. Thus existence for a general representation, denoted $u\hookrightarrow v$, is exactly nonvanishing of the product of the corresponding Schubert classes on $\operatorname{Gr}(z,v_0)$. The usual Grassmannian intersection rule applies in any codimension. General translates have the expected dimension if nonempty, and a nonempty effective intersection has positive degree against complementary powers of the Plücker class.

If the original subobject problem is finite and nonempty, every tower over a central solution is a point. Otherwise a positive-dimensional Grassmannian at some step would give infinitely many lifts. The normalized ordinary problem has top area and the same degree and permutation group. The correspondence is equivariant, and adding adapted frames or completing partial flags adds purely transcendental parameters.

**Reset the marks at every recursive call.** For the next ordinary problem start again with subobject dimensions $i$ on the marked rows, and complementary dimensions $w-\mu_i$. The original quotient $v-u$ may decrease along a discarded portion of an arm. For example, on $\operatorname{Gr}(4,9)$ with input
$$
   (4,2),(4,1),(2,1,1),(1,1,1),(1),(1)
$$
the fourth arm of the reduced problem before normalization has ambient dimensions $(5,6,7,9)$ and required dimensions $(0,2,3,4)$. Their difference decreases. Treating this difference as an injective flag would invalidate the recursion. Normalization gives a problem of degree two and the original action is $[(3,1),(2,1)]$.

## 3. One reduction from the partitions

Compute the degree $d$ and off-diagonal profiles by [Profiles, §3](Profiles.md). Stop in degree at most one. If there is just one off-diagonal profile, the answer is $[(d,1)]$. Otherwise choose the profile with **largest intersection**, say central dimension $p$ and marked jumps $I_i$. On the ordinary marked star put
$$
 \begin{aligned}
 &h_0=k,\quad q_0=m,\quad a_0=p,\\
 &h_{ij}=j,\quad q_{ij}=m-\lambda^i_j,\quad
 a_{ij}=|I_i\cap[1,j]|,\qquad b=h-a,\quad c=q-b .
 \end{aligned}
$$
Here $a$ is a dimension vector. The flags have their original labels. Use the Euler pairing with the source of each arrow in the first argument.

### Computing the change of dimension

Let $|z|$ sum all entries of a dimension vector. Determine the two extrema
$$
 \begin{aligned}
 \alpha&=\arg\max\{|z|\mid a\le z\le h,\ z\hookrightarrow h,\ \langle z,c\rangle=0\},\\
 y&=\arg\min\{|z|\mid 0\le z\le b,\ z\hookrightarrow q,\
       \langle a,q-z\rangle=\langle\alpha,q-z\rangle=0\}.
 \end{aligned}
$$
These prescriptions give unique vectors. Indeed the largest and smallest actual objects in [Primitive, §3](Primitive.md) dominate or are contained in every other choice, and they satisfy the indicated bounds. All generic inclusions in each finite list can be tested simultaneously on a general representation. One can optimize the central dimension first and use the sum of arm dimensions to settle ties. Section 2 makes each inclusion test an ordinary Schubert product since both $h$ and $q$ increase weakly on the arms.

For fixed central dimension, process the arms one by one. Keep one extremizing prefix for each pair consisting of the running Euler scores and a Schubert basis shape occurring in the product. Extension by an arm uses only that shape and those scores. The remaining weight is additive, and nonnegative Littlewood–Richardson coefficients preclude cancellation. This proves the dynamic programming rule used in the implementation. If $Q(b)=0$, then $\langle a,b\rangle$ and $\langle b,c\rangle$ are nonnegative and sum to zero by balance, so $\alpha=h,\ y=0$.

Put
$$
        t=\alpha+y,\qquad \beta=\alpha-a-y,\qquad v=h+q.
$$
The transform and its pairing table give $\beta\ge0$ and $Q(\beta)=0$. When $\beta_0=0$, positive definiteness off the center gives $\beta=0$. Each of the following auxiliary problems is a finite nonempty incidence on the **same** injective ambient star before normalization.

### Case A. The transform collapses edges

If $\beta=0$, compute $e$ for dimension $t$ in $v$ by §2. The map to this problem identifies precisely the solutions in each complete nearest component. Recurse on the normalized degree-$e$ problem. Prepend $(d/e,1)$ to the answer. Independence of the $S_{d/e}$ actions across the components is the substantive input of [Full, §6](Full.md).

### Case B. The transform preserves edges

Suppose $\beta\ne0$. Let $d_-,d_+$ be the degrees for $t-\beta,t+\beta$ in $v$, respectively. These dimensions occur as intersections and sums of the ends of edges. Both problems are balanced by the pairing table. They contain no other solutions by transitivity. At a transformed point $L$ let $r$ count possible edge intersections in $L$ and $s$ possible edge sums through $L$. The [rectangle of neighbors](Primitive.md) identifies the neighbors with all $rs$ combinations.

A given intersection in $L$ lies in exactly $s+1$ solutions, namely $L$ and the $s$ neighbors with that intersection. Indeed a different solution containing it has distance at most $\beta_0$, so must be a neighbor and have exactly this intersection. Dually a given sum contains $r+1$ solutions. Double-counting gives
$$
  dr=d_-(s+1),\qquad ds=d_+(r+1).
$$
This argument includes complete components. In particular $d_-d_+<d^2$ and
$$
  r=\frac{d_-(d+d_+)}{d^2-d_-d_+},\qquad
  s=\frac{d_+(d+d_-)}{d^2-d_-d_+}.
$$
Let $N=r+s,\ j=\min(r,s)$. Recurse on the minus problem if $r\le s$, and on the plus problem otherwise. Its degree is
$$
               e=d\,\frac{j}{N-j+1}<d.
$$
The other degree need not be smaller. For four copies of $(2,2,2)$ in a $6\times4$ box the degrees $(d,d_-,d_+)$ are $(10,10,5)$.

* For $j=1$ the smaller problem indexes the complete components. Prepend $(N,1)$.
* For $j>1$ the smaller problem already has bottom level $(N,j-1)$. Replace it by $(N,j)$ and keep the remaining levels. This is precisely the bottom-family assertion in [Full, §7](Full.md). The identification of the smaller action on each family uses the **same actual letters**. Faithfulness alone would not identify an arbitrary abstract action of an isomorphic group.

In particular every step decreases the positive degree. There is also a sharper bound on recursion depth below.

## 4. The distance distribution determines the action

**Verified in Lean.** The [formal proof](RecoveryLean.md) uses a separate induction on consecutive comparisons and includes an executable decoder. The algorithm in sections 2 and 3 starting from the input partitions remains a written proof.

**Theorem.** Fix any one geometric generic solution $H$. For each positive integer $b$, count the solutions $P$ at distance $\rho(H,P)=k-\dim(H\cap P)=b$. Keep only the nonzero counts in increasing order of $b$. This ordered list of integers determines the entire permutation action up to relabeling.

We use the full wreath and inertia arguments. This deduction does not follow from the unordered set of possible intersection dimensions.

### Identifying the order of the distances

At one level $(N,j)$, let $D$ be the product of the sizes of the levels strictly inside it. Two leaves first differing here, when read from the outside, are classified by the number $u$ of letters exchanged between the two choices of $j$-subsets. Indeed the two independent groups on the later choices act transitively there and $S_N$ is transitive on pairs of subsets with fixed intersection. Thus each $(\mathrm{level},u)$ gives exactly one ordered-pair orbit. Each has its own distance by [Profiles](Profiles.md).

We spell out the needed sign input to avoid assuming a numerical ordering of the orbitals. At any parent there is a divisorial inertia generator acting first at this level and performing any specified transposition $(a\,b)$ there. Over each moved child its signs are constant on all descendants. The two sides containing $a$ and $b$ respectively have opposite signs. This follows from [RankTable, §§3.1–3.3](RankTable.md) and also directly in the full wreath induction as follows.

* At the bottom use the product of the signs of the bottom letter permutations and [Full, §6.4](Full.md). The quadratic character forces an internal generator. The single-transposition and orientation arguments there use just nearest adjacency and strict comparison. Conjugation gives any desired pair of letters.
* When complete components are collapsed, lift higher generators at the same divisor. Mixed containment or the nearest transform transfers the sign to all descendants. When $(N,j)$ is recovered from $(N,j-1)$, a higher generator moves a whole family. Its signs on the incident subsets agree by the mixed comparison. Every larger subset has such a predecessor in its family. The incidence graph of successive subset sizes is connected within each family, so this transfers the common orientation. These steps use the strengthened induction in [Full, §7](Full.md) and require no reordering of levels.

Take two distinct leaves under the same moved child. They are in different swaps and have the same sign. Switching just one gives an adjacent pair of children. By [strict comparison, Recursive §4](Recursive.md), their original distance was **smaller** than the distance of an exchange of one letter here. This orders all inner levels before the present one.

For $1\le u<j$, choose two $j$-subsets at exchange size $u$ both containing $a$ and missing $b$. Their union has size $j+u\le2j-1<N$, so such choices exist. Their signs agree. Switching just one increases the exchange size to $u+1$, so the distance strictly increases, by the same comparison. This orders the distances *within* a level.

### Decoding the counts

Concatenate the following lists, **innermost first**. At $(N,j)$ the list is
$$
         D\binom ju\binom{N-j}u,\qquad u=1,\ldots,j .
$$
The two binomials choose the removed and added letters. There are $D$ choices below the resulting subset. This proves the formula. In particular the number of off-diagonal orbits is $\sum j$. The degree is $\prod\binom Nj$. By the Lean rank bound
$$
       2\sum j\le\min(k,m)
$$
and the coefficient 2 can be replaced by 3 with at most three flags. Each reduction in §3 removes one off-diagonal orbit. The initial number of such orbits bounds the depth even if the shapes and number of rows change. The [four-rectangle construction](Wreath.md) realizes every list with $k=2\sum j$ and $m=2\sum(N-j)$, so the universal smaller-side bound is sharp for each prescribed list.

To decode, let $v$ be the first remaining count, with any prior factors divided out. If there is a second count call it $w$.

1. For $j=1$ we have $N=1+v$. There is either no second count or it is divisible by $1+v$.
2. For $j\ge2$ there is a second count and
   $$
      v=j(N-j),\qquad 4w=v(j-1)(N-j-1)=v(v-N+1).
   $$
   Since $0<(j-1)(N-j-1)<v+1$ and $\gcd(v,v+1)=1$, the integer $v+1$ cannot divide $w$. Thus this case is recognizable. Read off $N=v+1-4w/v$ and solve $j(N-j)=v$ with $j\le N/2$.
3. Verify and remove the first $j$ entries, then divide all remaining entries by $\binom Nj$ and repeat.

This proves uniqueness of the decoded action. The method recovers the isomorphism type of the permutation action, even though pair colors alone on a fixed labeling can admit extra permutations, such as complementation.

### Why both order and multiplicity matter

Here are three problems on the **same** Grassmannian $\operatorname{Gr}(4,9)$, each of degree six. Each has off-diagonal intersection dimensions exactly 2 and 0.

| Partitions | Counts at intersections 2, 0 | Levels, inside first | Order |
|---|---|---|---:|
| $(2,2)$ four times, $(1,1,1,1)$ | $4,1$ | $(4,2)$ | 24 |
| $(4,2),(4,1),(2,1,1),(2,1,1),(1)$ | $2,3$ | $(3,1),(2,1)$ | 72 |
| $(4,1),(3,1),(2,1,1),(2,1,1),(1,1,1)$ | $1,4$ | $(2,1),(3,1)$ | 48 |

The first restricts the four-plane problem to a hyperplane. The third is a composition of a degree-three and a degree-two problem. The first and third even have the same *unordered* multiset of counts. The [independent audit](ValencyAudit.md) computes the counts directly without using the full wreath theorem.

## 5. Checks against existing results

Run these from the repository root using Python 3.11 or later. The last command takes the authors' [raw data file](https://franksottile.github.io/research/stories/GIVIX/Williams/Raw_data.txt) as a local argument. No download is performed by the script.

~~~sh
python -B -m unittest -v checks.test_schubert_profiles checks.test_schubert_group
python -B checks/verify_compositions.py
python -B checks/verify_groups.py path/to/Raw_data.txt
~~~

The [Gr(4,9) classification of Martín del Campo, Sottile and Williams](https://arxiv.org/pdf/1902.06809v4#page=18) and the [authors' archive](https://franksottile.github.io/research/stories/GIVIX/index.html) give a useful test. Use their 154-record file, whose SHA-256 after conversion to LF is `27ed2fe4db17fd3e97935f5ac2089e4f9516de7ab95cbb44dfb794d98e44afa2`. Other lists on that site have different filters, as explained in [Profiles, §4](Profiles.md).

| Levels | Order | Number predicted in the file |
|---|---:|---:|
| $(2,1),(2,1)$ | 8 | 99 |
| $(2,1),(3,1)$ | 48 | 20 |
| $(3,1),(2,1)$ | 72 | 25 |
| $(5,1),(2,1)$ | 28,800 | 9 |
| $(4,2)$ | 24 | 1 |

The totals agree. Separately [the check](../checks/verify_groups.py) enumerates the permutations for each of these five actions and computes their cycle types. All observed types across 7,629,631 samples occur in the predicted groups. For 152 records the observed support equals the full predicted support. For 153 records the observed support is contained in that of only one of the five groups, namely the predicted one. Compatibility with samples cannot establish a Galois group. For independent geometric counts of the distances, including cases with four wreath levels, see [the valency audit](ValencyAudit.md).
