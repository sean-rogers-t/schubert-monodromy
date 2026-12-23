# How we study Schubert monodromy

**Can we choose any input to move?** Yes, for a special Schubert problem
with general stationary inputs. **Can we then choose any pencil?** No.
That distinction is a useful test of the way we use AI agents in this project.

## What a referee can catch

Take the [opening example](README.md) on $\operatorname{Gr}(3,5)$ with
conditions $(2,1,1,1,1)$. The first input $K_1$ is a line and the second
$K_2$ is a two-dimensional vector space. Choose the pencil of **all lines
inside $K_2$**. Every solution $H$ containing the moving line automatically
meets $K_2$. One condition has disappeared.

For each parameter the quotient by the moving line leaves a two-plane in
four dimensions. The remaining three conditions cut the four-dimensional
$\operatorname{Gr}(2,4)$ by at most three hyperplanes. At least a curve of
solutions remains. There is no two-sheeted cover here.

The [internal referee report, page 1](papers/branch-review/schubert-branch-review.pdf)
uses this example to challenge a heading in the draft. [Theorem B](papers/monodromy/schubert-monodromy-pencils.tex)
already has the right quantifiers. Pick **any index**, fix the other inputs
generally, then choose a **general pencil** for that index. Which pencils
work can depend on the fixed inputs.

## Who does what

Sean Rogers chooses the research questions and priorities. OpenAI Codex
agents help develop arguments, search for counterexamples, write drafts
and formalize proofs. A *skill* is a set of instructions for organizing
that work. It adds no mathematical hypotheses or authority to a result.

**`$research-team` divides the work.** A coordinating agent states the
claim and reconciles disagreements. A theorist attempts a proof or a
different derivation. A verifier translates the statement into Lean or
checks a prediction by calculation. A referee looks for a failure starting
from the definitions and checks the cited inputs. Roles rotate. When
possible the referee receives the claim before seeing the proposed proof.
This is internal review, and agents can share the same blind spots.

**`$research-loop` keeps the question fixed across attempts.** Select one
missing implication, state what would falsify it, and test the weakest step.
Record what survived, what failed and the next obligation. For the pencil
question, the special pencil above rules out stronger wording. The next
check is whether the formal theorem really permits fixing the stationary
inputs first. The [audit of that order](docs/PenAuditSlice.md) follows the
definitions all the way to permutations of solution subspaces.

## What a reader can verify

| Question | Evidence | Limit |
| --- | --- | --- |
| Does the formal statement allow every choice of moving index? | Read `Schubert.Special.one_input` in [PenTheorem.lean](Schubert/PenTheorem.lean) and its [ordered version](Schubert/PenOrder.lean). | The counterexample above is a written argument. |
| Do the two general choices give different invariants? | [PencilExample.lean](PencilExample.lean) proves the triples $(2,1,4)$ and $(2,0,2)$. [A separate Python calculation](checks/branch_cross.py) tests the Lean evaluator using inverse Pieri and adjunction. | Agreement on examples alone cannot prove the general theorem. |
| What did GitHub check? | The [workflow](.github/workflows/lean.yml) builds the libraries, audits dependencies, replays proofs and runs the cross-checks. See the [reproduction instructions](README.md#build-and-verify). | A green run checks the encoded statements with their hypotheses. It cannot decide whether the prose says the same thing. |

The [arbitrary-partition work for $k\leq 3$](ThreeBridge.md) illustrates
why we preserve open obligations. The [incidence review](ThreeFinalReview.md)
checks that the formal action is the action on actual planes. The final
theorem [`symmetric_of_fixed_field`](ThreeGlobal.lean) explicitly takes a
fixed-field hypothesis. The [field argument](ThreeInertiaReview.md) is
written out for algebraically closed constants. Formalizing that input
remains a separate task even when every automated check passes.

The companion [Springer–Borel and Cayley project](https://github.com/sean-rogers-t/springer-borel-cayley)
uses the same research skills with written proofs and exact computations.
