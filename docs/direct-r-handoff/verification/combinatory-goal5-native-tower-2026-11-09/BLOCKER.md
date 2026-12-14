# Blocker: directly folding into the same tower-prefix package

This is a proved obstruction to the tested **motive instantiations**, not a
proof that prefix closure, this tower relation, or internal consistency is
unattainable by another construction. The full native-domain/soundness stage
remains open.

Write T(h,b) for the new native tower graph. Its motive has exact rank 8 and
its fibre rank 10. The external prefix proof selects an endpoint and a tower
witness at the smaller height. The corresponding direct native motives are:

```
E+(h) = Pi R:U0. (Pi b:C. T(h,b) -> R) -> R
E-(h) = (Pi b:C. T(h,b) -> Bottom0) -> Bottom0
```

Both have rank **12**. `package_sorted` proves their formation, and
`package_not_motive` uses original uniqueness of typing to rule out rank 8
for every originally typed height code, in every context. This is stronger
than an inconclusive checker failure. Negative existence by itself does not
repair this particular rank mismatch.

Two further direct translations were tested:

1. Opening only the result R and retaining an original child graph gives a
   callback `T(h,b) -> R` of rank **11** (`callback_sorted`). It cannot serve
   as the required rank-8 invariant either.
2. Opening the output graph algebra and retaining both its current result
   and a predecessor state uses a Church pair of two U8 types. Both its
   positive and negative forms have rank **10** (`pair_sorted`). This
   particular predecessor-style state package still exceeds the input motive.

The arithmetic lemmas show the corresponding rank gaps persist when the same
indices are raised together. They do not claim that every possible prefix
algorithm requires these packages.

## Checked alternative and remaining issue

`lower_typed` genuinely lowers a high graph to a U6 observer. A pair of U6
results can fit a U8 motive, so a stratified observer construction remains a
possible repair. However, the output accepts weaker motives. No theorem here
recovers the original observer strength, proves repeated restriction at one
fixed domain interface, or derives the resource admission needed by native
source soundness. Calling this map domain closure would leave the essential
obligation unproved.

A second possible repair is a literal coded numerical history with independent
generation and low checking validity, carrying the negative resource consumer
through restriction. The existing U4 guard package is relevant, but it does
not already prove this tower-domain theorem. A new domain may depend on the
independently specified numerical history, never on successful normalization,
source soundness or the desired consistency assertion.

Do not restart quantitative bounds or reinterpret standard witness realization
as internal closure. The next experiment must retain the same resource-consumer
interface under arbitrary repeated prefixes and then successor/arithmetic
closure; merely obtaining another lower observer does not finish the stage.
