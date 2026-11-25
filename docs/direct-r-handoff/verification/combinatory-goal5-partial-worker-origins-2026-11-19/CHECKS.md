# Step 2, partial worker calls and dependent classifier origins

## What has been proved

For an accepted original binary proof of length L and a call starting at a specified field of its retained typing memory, every original reduct of every reachable partial call has arithmetic term code below tower(6L + 86, 2). The path records earlier successful sibling calls, so the bound applies before the enclosing computation finishes. Success from sufficiently high fuel is a separate result. Success at the particular rank required by the joint judgment still requires its typing argument. The declarations are in `BinaryPartialWorkerCodes.partial_reduct_code` and `NormalFormProfileFuel.profile_success`.

Four modules give closed deductions in elementary arithmetic (EA). The profile records a step bound H and endpoint code bound V for histories in a supplied original step table. A normal term admits height zero. For a scoped beta redex with the specified table capacities, a profile at H + 1 constructs its actual substitution result with a profile at H. With both operands normal, the converse holds under the explicit local bounds. Along any coded history of length l, a profile at h + l gives the same code bound V at the endpoint with height h. The source profile and model premises in these implications remain explicit. See `ArithmeticPartialWorkerProfile.universal_reset`, `ArithmeticTerminalWorkerProfile.universal`, `ArithmeticLambdaWorkerProfile.universal` and `ArithmeticWorkerHistoryProfile.universal`.

The native proof relates worker results to their original typings. Matched domain and codomain grades support rank descent and give an independent bound for closed, typed decorated memory. `OriginalApplicationWorkerOrigins.beta_reset` tracks both the substituted body and its classifier to genuine original reductions. `TypedWorkerOriginMemory.substituted_fields` bounds all fields after replacement in an observed normal typing, from the sizes of that typing memory and the images. `NormalizedSourceReductBounds.initial_descendants` now bounds the lean memory directly by pruning the full typing memory. Its statement and input bounds are preserved.

For a neutral dependent application, the generated classifier need not occur on any reduction of the visible term. `OriginalNeutralClassifierOrigin.construct` extracts the exact classifier certificate used by the original checker and preserves its declaration metadata in the typed redex (λx:A. B) u. For rank R and input mass bounded by tower(h, 2), every descendant of this retained classifier fits tower(h + R + 43, 2). If successive classifiers already have product heads, `OriginalNeutralClassifierSpine.execution` identifies the certificate after j applications with the checker's actual output. Its mass is bounded by (initial mass + M + 4) raised to 4^j. When the context, arguments, starting classifier and visible spine fit the stated input bounds, the final mass is at most tower(h + 11, 2) and the rank bound is preserved throughout.

## Why the general case stays open

The well-formed family in `DetachedClassifierProfile.detached_failure` has a normal visible application, function, argument and product classifier. They all satisfy a node ceiling of 4j + 3. Substituting the argument twice into the codomain produces a normal classifier with 8j + 5 nodes. Already j = 1 gives 7 and 13. This rules out passing independent bounds for the visible terms unchanged to the generated classifier. The typed auxiliary redex above accounts for that growth in a single application.

The remaining obligation is to derive a uniform source allowance in EA for the **whole typing evidence needed at a change of origin**. In particular, a generated classifier may need reduction or conversion before its product components can be used for the next call. The bound for exposed products covers an arbitrary run between such changes. Charging an extra rank-dependent tower height at every change still requires a polynomial bound on their aggregate cost in the original binary length.

Several available lemmas constrain the next experiment.

- An original conversion explicitly retains its target premise. An observed normal classifier in the same context is a reduct of its original classifier by `OriginalApplicationWorkerOrigins.observed_type`. That fact controls its term. The construction still needs evidence for the hidden premises of its next typing judgment.
- `CertificateStructurePaths.ranked_counted_path` preserves the transport rank and bounds the structure of a checked certificate along an actual exposure path from an already cached packet. `path_mass_tower` bounds the iteration once the source profile, path length and initial packet bounds have been supplied. Equality witnesses and re-entry into the next decorated typing require their own justification.
- `NormalizedLeanCoverage.coverage_step` and `NormalizedLeanTransport.composed_coverage` give native coverage after hereditary replacement. Their proofs call `sorted_replacement` or `hereditary`. Using either as an internal starting assumption would reintroduce the totality obligation.

The next proof should treat the first product exposure after an exposed spine. Start with the carried original certificate, the actual coded exposure path and the earlier completed sibling results. Construct the two product-premise origins with the residual source budget. Then prove that the same allowance survives arbitrary alternation of exposure and application before using it in the joint EA induction.

## Verification

The final build used a fresh absolute Dune build directory and the transitive project-source closure of all seventeen edited or new modules. It compiled 713 canonical sources and one audit module in 182.204 seconds. The audit printed 83 individually delimited assumption reports, all closed. Recursive Rocq checking with VM conversion completed in 76.636 seconds. A fresh build and recursive check of the pristine upstream rank library at `723cf2ec61c737ae82ba33d2e7db44f650122b0e` took 2.751 and 6.849 seconds. All four commands exited zero. Both recursive reports list only inherited dependent functional extensionality and report no unsafe guard, positivity or universe settings. The toolchain used Rocq 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2 and Dune 3.23.1. [Commands, UTC completion times, exits and log digests](results.json).

The first root-level incremental run stopped because historical archived workspaces contain duplicate Dune package definitions. The successful acceptance used isolated copies of the canonical sources. The archive includes compiler feedback from that initial failure and the subsequent repairs, a pilot clean build before the final spine theorem, and the complete sources and Dune configuration of the final focused build. Repository-wide CI was outside this check. Sixteen proof files were added. Of 4,859 prior proof files, 4,858 matched byte-for-byte and the revised proof preserves its public type. HEAD, index and staged diff matched the preceding handoff. [Source preservation](preservation.json) · [Revised proof](initial-descendants.patch) · [Final build inputs](acceptance-inputs.tar.gz).

To reproduce the proof and its explicit reports with the pinned local switch, extract the snapshot into an empty directory and run its development driver.

```bash
audit_dir=docs/direct-r-handoff/verification/combinatory-goal5-partial-worker-origins-2026-11-19
snapshot_dir=$(mktemp -d)
tar -xzf "$audit_dir/acceptance-inputs.tar.gz" -C "$snapshot_dir"
(cd "$snapshot_dir" && bash tools/check-rocq-dev.sh theories/self_consistency/PartialWorkerProfileAudit.vo)
```
