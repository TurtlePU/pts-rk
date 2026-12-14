# Rank constraints on native assembly and re-entry

This is a mathematical calculation from the literal existing schemas and
`Ranks.RankSorts`, not a new kernel-checked staged implementation. It identifies
an obstruction to one proposed architecture, not to internal consistency or
every native substitution transformer.

The original product rule is `rank(Π x:A.B) = max(rank(A)+1, rank(B))`.
Let `A_p` change only the Analysis motive from U4 to `U_p`, retaining its
existing operation fields. Let `W_w` similarly change only the Walk motive.
For `p,w >= 4`, the fibre ranks are

```text
a(p) = max(12, p+2)
b(w) = max(18, w+2).
```

Recursive method arguments contribute `p+2` or `w+2` after the methods are
quantified. Existing Analysis operation fields give the floor12, while Walk's
lift-chain fields give the floor18. Staging those dependencies can increase
these bounds. The relevant definitions are `predicate`, `args_from` and
`fields_from` in `ResourceAnalysisNative.v` and `ResourceSubstitutionWalk.v`.

Directly returning a first-class `W_w` from the `A_p` fold requires
`p >= b(w)`. Reconstructing `A_q` by opening its target algebra before the
`W_w` fold requires `w >= q`. Same-stage re-entry, `q=p`, would require

```text
p >= b(w) >= w+2 >= p+2.
```

Thus increasing both motives cannot repair this materialize-Walk-then-consume
architecture. Directly returning `A_p` already fails because `a(p)>p`.
These inequalities express necessary bounds; strict inequalities do not supply
cumulativity. Any padding to an exact larger motive must itself be constructed.

Church packaging does not hide the increase. For a payload `T:U_t`, raw output
indices of type `C`, and answer sort `U_r`, the package

```text
Π R:U_r. (Π outputs:C. T -> R) -> R
```

has rank `max(5,t+2,r+1)`. Packing the current Walk therefore requires at
least U20; packing an opened target predicate at rank p requires at least p+2.

An algebra-parametric construction can avoid this particular obstruction:

```text
λ source targetPredicates targetMethods.
  source transformedPredicates transformedMethods
```

It opens the target algebra before source elimination and returns an
application of its predicate, without placing a first-class output certificate
inside the source motive. With independently computed output indices, a motive
`λ sourceIndices. Π stream:C. P(computedOutputIndices sourceIndices stream)`
has result fibres of rank p for p>=4. This is only a candidate shape: the actual dependent
equations, classifier transport, guards, stream threading and re-entry remain
unproved. Adding high-rank inputs inside that motive can invalidate the bound.

The current endpoint core demonstrates target-algebra abstraction at a smaller
scale: `term_template` opens the original Analysis fields, then folds Walk into
`Unit4 -> P(endpointIndices)`. Its selected case still uses the independent
U4 Analysis and existing lift-chain endpoint. It is not a higher-stage endpoint
or an upcast. Existing nested generation/comparison/operation folds retain
their original stages unless separately reconstructed and checked.
