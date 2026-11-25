# Step 1: low-validity re-entry is blocked

The five new modules pass [fresh acceptance](acceptance/final.json): all 95
public declarations are closed, all 90 source versions and 91 compiled objects
match, and the full recursive VM inventory equals fresh pristine exactly.
No new axiom or unsafe entry is introduced. [Commands and retained evidence](COMMANDS.md).

The blocked obligation is recovering a native target Analysis at the same
resource classifier from raw source Analysis and the unchanged U1-valued Valid.
This is stronger than substituting with independent, already compatible input
analyses. The latter's external accepted-input theorem remains proved, and its
standard native realization audit found no clause mismatch.

## Concrete instance

Write `o` for the ground resource classifier and `A = [] => o`. Use the original
annotated term `(λx:U0. x) U0` and resource certificate

```text
rapp (rabs (rvar A)) (rcons rconst rnil).
```

The raw source Analysis has empty context and classifier A. Its residual is
false: the argument's actual classifier is o, which is compared with A. The
classifier A itself is well formed. The actual worker and root-beta wrapper
return `rconst`; the substituted object term is U0 and its constant certificate
has classifier o.

[ResourceSubstitutionLowValidityExample.v](../../../../theories/self_consistency/ResourceSubstitutionLowValidityExample.v)
checks these exact computations and constructs actual native source Analysis,
original Scope and a residual program evaluating to false. In the well-formed
open proof context `h : Bottom0`, with `Bottom0 = Π X:U0. X`, that residual's
unchanged low Valid is inhabited by h through conversion. This is not a closed
accepted-input counterexample: the external resource checker rejects the source
certificate, as it should.

## Why no alternative target witness repairs it

[LowValidityBoundary.v](../../../../theories/self_consistency/LowValidityBoundary.v)
proves, for every p>0 and every original-PTS term, that

```text
Π X:U_p. Bottom0 -> X
```

is uninhabited. The proof uses the original external strong-normalization
theorem, typed normal forms, product-rank inversion and typing uniqueness.
It is not a proposed internal normalization proof or a failure of one template.

[ResourceAnalysisIndexSeparation.v](../../../../theories/self_consistency/ResourceAnalysisIndexSeparation.v)
constructs an actual native separator: an Analysis of `U0/rconst` at classifier
A, with any residual, yields arbitrary `X:U4`. Its U4 motive maps every genuine
Analysis constructor to an inhabited Unit4, but maps the incompatible constant
and arrow indices to X. The raw carrier selects types using the rank-one answer
carrier `U0 -> U4`; it does not convert a low-rank inhabitant to a high-rank one.

[ResourceSubstitutionReentryBoundary.source_valid_without_reentry](../../../../theories/self_consistency/ResourceSubstitutionReentryBoundary.v)
combines these results. It exhibits the native source Analysis, Scope and low
Valid evidence, while excluding **every** typed residual and native Analysis
witness for the computed constant certificate at the required classifier in
the same open context. The target is the actual
`AnalysisAt` application, not a replacement judgment. Thus dependent output
packaging with the required typed output extraction, a different producer
program or opening the target algebra first cannot supply this exact re-entry
conclusion from these inputs.

The source and all raw data are standard quotations. Adding their usual
generation or Boolean-canonicality guards does not address the mismatch.
Increasing the outer motive rank does not change the noninhabitation result.

## What remains possible

The earlier joint Walk/Arguments constructors and consumers remain valid.
Their independent compatible input analyses are essential: at beta re-entry,
the argument graph provides its actual classifier o and a comparison with the
binder's expected A. Converting that into replacement Analysis at A is precisely
the unsupported step. The result does not refute external accepted-input
substitution, original PTS preservation, or internal consistency.

Step 1 is therefore **not complete**. Before further producer engineering,
choose and test a revised invariant together with its original-typing use:

1. Supply stronger certificate coherence or constructive comparison evidence,
   independently derived from the chosen original typing/certificate data.
   Do not assume the desired replacement or target Analysis, or claim that
   low Valid generates the stronger evidence. Original typing of the object
   term alone is insufficient: `(λx:U0. x) U0` is itself typable at U0. The
   evidence must connect the chosen resource certificate to its construction.
2. Alternatively, retain the target's actual classifier and express the needed
   compatibility through lower-rank semantic observations, avoiding this exact
   classifier-preserving Analysis conclusion. Prove closure, re-entry and
   eventual Bottom separation for that revised interface.

The concrete example above is a mandatory check of either design. Standard
worker realization remains open and cannot by itself remove this blocker.
After a viable re-entry invariant, all-six-rule original-PTS soundness and the
exact closed `J(NAT(C))` inhabitant with Hilbert/MM0 transport still remain.
