# How much information is in the monodromy degree?

[Main theorem](LittlewoodRichardsonLean.md) · [Two-row algorithms](LRTwoRows.md)

In two rows, the group in positive degree is always symmetric on the solutions. This makes deciding its **type** easy. Determining its **degree** can encode any #P counting problem. Here is a precise distinction for binary row lengths and a variable number of explicitly supplied labels.

## Exact reduction proved in Lean

Take positive integer items $a_1,\ldots,a_n$ with labeled positions and a target $0<t\le\sum_i a_i$. Write $N$ for the number of subsets summing to $t$. The theorem [`ThreePlane.Compute.LR.Margins.metric`](../ThreeGlobal/ExchangeLRMetric.lean) constructs a width $m$ and $2n+3$ **pairwise distinct** numbers $w_i$ with $0<w_i<m$ such that

$$
\begin{gathered}
m\le (2n)!\,2^{n+1}\,5^n\left(\sum_i a_i+t+2\right),\\
\operatorname{algorithm}(2,m,[(w_1),\ldots,(w_{2n+3})])
=\operatorname{positive}(D,[(D,1)]),\qquad D>1,\\
 N=((-1)^n D)\bmod 2^{n+1}.
\end{gathered}
$$

Here the residue is least nonnegative. The source function `subsets` satisfies the usual include-or-omit recursion, so equal input items count as different positions. The output uses the public monodromy function on raw partitions. The validity, geometric cardinality and both permutation actions also follow from [`algorithm_positive`](../ThreeGlobal/ExchangeLRAnswer.lean).

### A table as a two-row problem

Let the column sums be $x_1,\ldots,x_h$ with sum $m=b+c$. A nonnegative integer table with row sums $b,c$ is specified by $0\le i_j\le x_j$ and $\sum i_j=b$. Query the singleton partitions with lengths

$$
             b,\;x_1,\ldots,x_h,\;c .
$$

The first strip creates gap $b$. The last strip must arrive at gap $c$ before closing it. The middle lower-row insertions therefore sum to $b$. Conversely a table gives legal insertions. Just before column $j$ the gap is
$$
       b-\sum_{r<j}i_r+\sum_{r<j}(x_r-i_r)\ge i_j .
$$
Thus the degree is the table count. [`Margins.bridge`](../ThreeGlobal/ExchangeLRMargins.lean) proves the more general state identity, with residual first-row demand bounded by the current gap. This hypothesis is essential. With gap zero, final strip zero, two columns of sum one and demand one, there are two tables and just one legal strip path. [`Margins.answer`](../ThreeGlobal/ExchangeLRMarginsAction.lean) covers every balanced pair of margins, including zeros.

### Force one choice from each pair

Set $R=\sum_i a_i+t$. Process the list backwards, starting with an empty exponent list $E$ and displacement $c=0$. When adding item $a$, put
$$
    v=\sum E+c+R+2,\qquad E'=(v,v+a,E),\qquad c'=v+c .
$$
Let $A_E(y)$ count subsets of $E$ of sum $y$ with sign $(-1)^{\text{cardinality}}$. At $y=c'+x$ a subset must take exactly one of $v,v+a$ whenever $\sum(\text{remaining items})-R\le x\le R$, where the remaining items include $a$. Omitting both leaves the target above the sum of the old list. Taking both leaves a negative residual. The two single choices give
$$
      A_{E'}(c'+x)=-A_E(c+x)-A_E(c+x-a).
$$
The inequalities persist for the two smaller problems. Hence at the final displacement, $T=c+t$ satisfies $A_E(T)=(-1)^nN$. The recursion also gives $T\le\sum E$. All the exponents are distinct and greater than one. See [`tag_correct` and `tag_size`](../ThreeGlobal/ExchangeLRTags.lean).

### Encode a signed count in one positive degree

Append one extra exponent $1$ to $E$. Write $h=2n+1$, $P=2^{n+1}$ and $M=(h-1)!\,P$. For each augmented exponent $e$ set the column sum to $Me-1$. Their total is $m=M(\sum E+1)-h$. Take $b=MT$ and the other margin $m-b$. Since $M>h$, both margins are positive. The table count is
$$
D=\sum_{\substack{J\subseteq [h]\\s_J\le T}}(-1)^{|J|}
       \binom{M(T-s_J)+h-1}{h-1},
\qquad s_J=\sum_{j\in J}e_j .
$$
One can derive this by excluding upper-bound violations from weak compositions. Lean instead telescopes finite differences in [`Margins.inclusion`](../ThreeGlobal/ExchangeLRBoxes.lean).

For $z\ge0$, the product $\prod_{i=1}^{h-1}(Mz+i)$ is congruent to $(h-1)!$ modulo $M$. Dividing the congruence by $(h-1)!$ **reduces the modulus** to $P$. Thus every binomial above is one modulo $P$. Toggling the extra exponent one cancels all subsets of the original $E$ with sum strictly below $T$. Those at $T$ remain. The [residue proof](../ThreeGlobal/ExchangeLRResidue.lean) and [extraction theorem](../ThreeGlobal/ExchangeLRHard.lean) give $D\equiv(-1)^nN\pmod P$. Since $0\le N\le2^n<P$, this determines $N$ exactly.

Modulo $M$ the initial margin, all columns and the final margin are respectively $0,-1,-h$. These residues separate the three kinds, and distinct exponents separate the columns. All weights are strictly below $m$, with at least four positive labels. The two-row multiplicity test therefore gives $D>1$ even when $N=0$. See [the distinctness and size proof](../ThreeGlobal/ExchangeLRDistinct.lean).

## Complexity consequences and attribution

**Written complexity argument.** The number of bits per output part is $O(n\log(n+1)+\log(\sum a_i+t+2))$ by the width bound. The recursive tags, factorial and elementary arithmetic can be computed in polynomial binary time. The exact degree has at most $1+\sum_i(1+\lfloor\log_2 w_i\rfloor)$ bits. Consequently only one oracle call and polynomial preprocessing and recovery are required. Targets zero or exceeding the sum have known answers on positive inputs.

For clarity, the counting hardness of the source can be seen directly. Use witnesses of a fixed polynomial length for each input length, with unique padding if needed. Encode the verifier as a polynomial-size Boolean circuit with at most two inputs per gate and fix the instance bits. Use a variable for each gate output and clauses of size at most three enforcing each gate truth table and acceptance. Each accepting witness extends uniquely. Keep unused witness positions as variables. Use one decimal place per variable and one per clause. A variable gives two positive items, one for each truth value, each with a one at its variable place and the number of satisfied occurrences at each clause place. Give each clause two further items, with digits one and two only at that clause. The target is one at variable places and four at clause places. No carry occurs, since the largest clause digit is six. Exactly one truth value is selected per variable. A satisfied clause has a unique selection of slack items and an unsatisfied clause has none. This preserves the number of accepting witnesses. Trivial or infeasible cases can be answered directly or sent to a fixed positive query with known decoded answer.

Conversely, for membership in #P guess the successive second-row increments in fixed-width binary slots and reject every illegal step. Check that the final gap is zero. Every path has one encoding. Invalid raw problems can be assigned count zero. Thus the two-row numerical degree is #P-complete under polynomial-time metric reductions and recovering the canonical level list is #P-hard even on the promised family. This argument gives no unconditional separation of complexity classes. It also gives no such lower bound for a yes/no test of full symmetry, or for a two-column input written out as explicit tall lists. The complexity-class definitions and machine model are outside this Lean development.

**Prior work.** Counting two-row tables is already known to be #P-complete. [Dyer, Kannan and Mount, §3](https://johnmount.github.io/mzlabs/JMPubs/Sampling%20Contingency%20Tables-Dyer.pdf#page=4). Two-row Kostka counting is treated by [Narayanan, Lemma 1 and Theorem 1](https://arxiv.org/pdf/math/0501176#page=5). The table-to-rectangle construction is a two-row instance of the identity attributed to Kirillov in [Panova, Theorem 5.1](https://hexagonmath.org/pdf/2611.01117v1#page=5). The unrestricted-height unary question in that preprint uses a different parameter regime. The metric encoding and explicit distinct-label promise here are deductions proved locally. No priority claim is made.
