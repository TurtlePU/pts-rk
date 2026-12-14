# Next: one joint Standard induction

This is a design, not a proved Standard theorem. Step 2 remains open.

The seven Q modules supply independent offset node/code envelopes, literal
head-path composition, and child-count witnesses with a strict reserve. P
already recovers arbitrary actual HeadPath facts in fixed destination models.
Do not restart a tower-height allowance at each Standard child.

## Global parameters and induction state

Use source original B/R, normalized N/T, HeadPath P/D, NormalStep M/Q,
TermNodes C/H, and Standard V/X. Keep all these models fixed in the induction.
The actual source helpers may depend on old carriers; construct and eliminate
them in the final wrapper. The destination capacities must not depend on them.

Global data: K0, S, b, e, J, L. Set K = K0 + S. S is the global node ceiling;
J counts head work; L is a separate larger code/descent clock. Q's potential is

    potential S j a = j*(S+2) + a.

State for current n,t,j,a,p,q:

* literal TermNodes(t,a), and a <= Quadratic.value b p;
* UniformNormalCodeStep.entry B R K S e q n t (actual Scope plus code bound);
* p+j <= J;
* q+potential S j a <= L;
* n+potential S j a <= K0.

Induct on the literal Standard TARGET CODE u, whose structural children are
strictly smaller. This is bounded EA induction, not native derivation induction.
The code/tree potential controls resources, not this induction's validity.
Quantify n,t,j,a,p,q in the point property. One bounded domain V+C+J+L covers
n/t/j by the actual Standard fact, a by the actual node fact, and p/q by state.

Joint output should be:

* source-helper Scope(n,u) and envelope E(q+potential S j a) for u;
* actual Standard(n,t,j,u) in the fixed destination Standard model.

No combined node bound for the two NORMALIZED children is needed. Only the
input subterm counts control further head work. Trying to add the two coarse
child node envelopes loses the correlation in zero-step cases.

## Models and destination data

Source assumptions are Q OffsetHeadEnvelope's node/code models at J/L, actual
source HeadPath and Standard models, HeadPathHistorySyntax.limit P <= M,
Quadratic.value b J <= S, and numeral5 <= e. Original/count models are obtained
from these assumptions; positivity of a is TermNodesPositive.positive, not a
new premise.

Let raw A = K + (J + Exp(E L)). All contexts, current sources, head endpoints,
local counts, and constructed Standard endpoints will be <= A. Destination:
original/normalized/head models can share carrier Z, and Standard has carrier Y.
Require HeadRecoveryCapacity.iterate(fixed_height,A) <= Z and
StandardBounds.limit A <= Y. HeadRecoveryCapacity.fixed_height = 213, independent
of J. P's tower_bound handles every local n,t,h <= A. Models are genuine
certificates. They can be supplied initially, then constructed/eliminated.
If final destination Scope is needed, add ScopeModelRecovery.capacity
(invoke Scope [A;A]) to the shared carrier allowance. This avoids a needless
native comparison between two syntax-computed heights. Keep source-helper
Scope in the induction; port final Scope after it.

## Head phase without a circular budget premise

For a Standard binary clause j=h+(i+k), h <= j. Node positivity and unit S >=1
give h+1 <= potential S j a. Therefore q+h+1 <= q+potential <= L BEFORE child
counts are extracted. Also p+h <= J and n+S <= K0+S. These discharge the
OffsetHeadEnvelope guards without assuming a child reserve.

Its output has exact bounded node witnesses at ENode=Quadratic.value b(p+h),
actual Scope of binary x y, and code envelope at q'=q+h+1. Original a <= ENode
follows by node-envelope monotonicity. ENode <= S follows from p+h<=J.

HeadBranchCounts.construct uses those facts and the original node fact t,a.
It returns r,s bounded by ENode, literal node facts for x,y, and BOTH reserves

    h+2 + potential S i r <= potential S j a,
    h+2 + potential S k s <= potential S j a.

For h=0, HeadPathZero.identity transports the ORIGINAL node witness to the
binary endpoint. For h>0, endpoint counts are extracted. Actual count positivity
pays the extra reassembly step. No node-count uniqueness theorem is needed.

StandardCodeEnvelope.children derives the actual child Scope and code entry
at q' for both fields, including binder annotations. Head operational offset
is p'=p+h. Child state time bounds follow from the reserves; context bounds
follow from StandardBranchPotential.binder_paid after reducing reserve to
charge. Use n<=Succ n for the left/application cases and next q n<=Succ n
for all right cases.

## Parent join

IH gives child endpoint envelopes at times

    t1 = q' + potential S i r,
    t2 = q' + potential S k s.

StandardBranchReserve.clock_reserve, with the parent's own time as L, proves
Succ t1 and Succ t2 <= parentTime=q+potential S j a. The final Q join lemma
StandardCodeEnvelope.node_before uses total order on t1,t2 and one affine code
step to assemble the original binary constructor within E(parentTime).
Use ScopeConstructors.node to reassemble actual source-helper Scope; its
query bound follows from n<=K and output code<=Exp(E L), which the code model
already covers. Do not erase lambda annotations.

Recover the actual head path with P's HeadRecoveryCapacity.recover, sized
uniformly by A. Combine that destination path and both IH Standard facts with
StandardConstructors.binary_intro. Its head query is covered by
StandardBounds.limit A. The existing constructor derives all local bounds
from accepted child facts. Literal branch equalities transport n,t,j,u.
The two leaf clauses use OffsetHeadEnvelope directly, enlarge the endpoint
envelope to parentTime, recover the head path, and use Standard sort/variable.

## Final initialization and helper elimination

For initial data n,t,J, choose b=t, e=t+16, S=Quadratic.value t J,
L=potential S J t, K0=n+L, K=K0+S. Construct the exact source node witness a<=t
from source Scope using TermNodesTotality, as N's UniformPathEnvelope does.
Start p=q=0. All state guards follow; root code padding fits e then E(0).

Enlarge original B once to cover old B, Numeric.head_limit(K+S), and
ScopeRecovery.capacity(scope_head K (E L)). Lift normalized N, HeadPath P,
and Standard V by generic relative model inclusion at their OLD carriers.
Construct NormalStep M=HeadPathHistorySyntax.limit P and node model with
C covering TermNodesBounds.limit B and TermNodes.query(B+M) S. These helper
carriers may depend on old source carriers, but all are existentially eliminated.
Destination carriers depend only on n,t,J through the fixed elementary formulas.

After this: integrate fixed Standard/readback recovery, original binary-source
resource coverage, bounded joint typing, actual bounded soundness and the literal
cut. This does not yet prove normalization or the internal consistency theorem.
