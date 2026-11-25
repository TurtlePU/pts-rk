# Low-validity rank and identity-iteration acceptance

30 October 2026. Two new original-PTS proof modules are freshly accepted.
The exact result and the remaining general resource-beta gate are described
in [LOW-VALIDITY-PILOT.md](../../../../theories/self_consistency/LOW-VALIDITY-PILOT.md).
Goal4 was completed first; its [separate evidence](../combinatory-deduction-2026-10-29/COMMANDS.md)
is not subsumed by this pilot.

## Accepted result

`LowValidityRankPilot` supplies Gen4 with fibre U6, explicit rank3-to4 padding
and a full-type-U7 eliminator on the existing C:U2. All raw trees have independent
structural generation witnesses. `ResourceBetaIdentityPilot` supplies an exact
restricted identity-grammar checker, Valid:U1, root transportsU3 and actual
iteration, same-rank generation production and transformed-driver reentryU7.
Quote/raw-source correspondence and original annotated beta are proved.
The checker provably cannot enforce two required resource premises.

| Check | Result |
| --- | --- |
| [Fresh build](acceptance/fresh.log) | 06:58:39–07:00:53UTC,134s,exit0 |
| [Recursive VM kernel](acceptance/kernel.log) | 07:01:38–07:02:49UTC,71s,exit0 |
| Pristine723cf2e build/kernel | 3s/6s,both exit0 |
| [Final audit](acceptance/final.json) | 130 exhaustive public declarations,145 closed reports,22 compiled/frozen/live source matches |
| Full assumption inventory | Identical to pristine; inherited dependent functional extensionality only, no unsafe entries |
| [Final note/PDF](note/audit.json) | Build27.334610s/exit0,inspection0;32 pages rendered,64 Rocq/207 Agda badges,303 links |

All results were retrieved. Exact commands, process completion/retrieval times,
versions and exits are in [acceptance](acceptance/RESULT.txt), including the
[snapshot driver](acceptance/AUDIT.sh) and [retrieval record](acceptance/retrievals.json).
The live additive audit-alias registration is separately recorded in
[dune-registration.diff](acceptance/dune-registration.diff); no compiled proof
source changed. Both new modules are included in the existing full audit alias
and the focused `low-validity-pilot-audit` alias. Full repository CI was not run.

## Feedback and source preservation

[Rank feedback](rank/RESULT.txt) retains four attempts, including two corrected
substitution-simplification failures, exact source versions and commands.
[Identity feedback](identity-pilot/RESULT.md) retains six attempts and an
explicit Rocq `-time` diagnostic. Repeated seed-fold syntax caused reflected
checking and kernel time; an ordinary lambda/application binds that proof once
for29 uses. No rule, checking limit or proof premise was weakened.

The immutable source snapshot and every compiled/live proof hash agree.
Inherited loadpath/notation warnings remain in the logs; no safety warnings
were suppressed. HEAD and staged diff are unchanged. No staging, commit or
push was performed. Prior user/concurrent work remains intact.

## Next gate

First test a separate U1-fold carrier of typeU3 with an actual Boolean AND
checker and explicit quotation/generation bridges. Then implement the honest
non-idempotent resource checker and `(λx.k x x)u` transport, preserving two
argument derivations and inverse occurrence origins. Follow with erasure and
one nested binder. The current checker is not that implementation.
[Branching design and rank tradeoff](identity-pilot/NEXT.md),
[duplication/provenance contract](rank/NEXT-DUPLICATION.txt).

No uniform soundness or internal consistency inhabitant is claimed.
The next exact read is `cat docs/direct-r-handoff/verification/combinatory-goal5-low-validity-2026-10-30/identity-pilot/NEXT.md`.
For bounded feedback use `bash tools/check-rocq-dev.sh @theories/self_consistency/low-validity-pilot-audit`;
cached success is not fresh acceptance.
