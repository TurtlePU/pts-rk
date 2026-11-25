# Complete executable transport work on supplied traces

**Step 2 remains open.** The ten new modules count the previously missing
transport computation and compose it with the original equality filler.

`CertificateSkeletonEndpointCost` instruments source/target construction,
beta substitution, application-type substitution and conversion peeling.
The raw bounds are independent of typing. `CertificateSkeletonRawBounds`
bounds retained views and packet substitution and proves every visit result
is already stripped. `CertificateSkeletonExecution.run` implements all five
annotated instructions with costed endpoint/view/packet operations; `run_value`
proves its value is exactly the existing `visit` on every raw input.

`CertificateSkeletonOutputBound.visit_mass` and
`CertificateSkeletonWorkBound.run_work` prove a common raw recurrence for
output structure and actual work, including failed branches. Its polynomial
step is paid once per instruction node. `CertificateSkeletonWorkPower`
proves `envelope k C + 128 <= (C+128)^(28^k)`: expanded mass is not used as
tower height. `CertificateSkeletonTraceWork.follow_run` feeds actual outputs
to successive visits, proves exact agreement with the old `follow`, and
bounds cumulative work/output from instruction-source bounds alone. It does
not require original checker acceptance for this raw estimate.

`BinarySkeletonWork` derives source bounds for a supplied accepted parallel
trace from the existing native source profile. At length at most that profile,
its work is bounded by tower(3L+28, seed(L)+6), hence by the old +400 resource
bound. `BinaryTransportExecution.execute` composes actual costed transport
and actual equality filling. Its binary theorem returns the original accepted
output with the requested subject/type and bounds BOTH complete execution work
and complete output tree code by tower(8*(L+1)^3+500,2). Supplied-tower and
fixed-small-input corollaries use the unchanged comparison.

The binary specialization assumes the accepted trace is supplied. It does not
cost construction of that trace or prove coverage of all three classifier
queries in the original producer's correctness proof. Native source profiles
still use native type-rank coherence; the independent internal coherence proof
and actual EA deductions remain open. The raw execution bounds themselves
need no typing/coherence hypothesis. The exact source/checker/PTS and A/C/J
are unchanged. These results do not finish stage 2 or establish its failure.

[Fresh verification and retained feedback](CHECKS.md).
