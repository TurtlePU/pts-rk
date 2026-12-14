# Substituted field resources

**Step 2 remains open.** These are native local bounds; they are not EA
proof data or complete internal-field provenance. [Verification](CHECKS.md).

`NormalizedEnvironmentSafety.convertible_substitution` inducts over the
original well-formed context. It obtains raw substituted declaration typing
from the earlier declarations before using conversion. This converts actual
normal/raw auxiliary environments to original `TypedSub` without assuming
that a substituted result is typed. Normal images are rank safe; raw images
use their explicit rank-safety input. A lambda readback preserves its outer
lambda, so the existing environment classifier bound controls newly exposed
redexes. `normal_replacement_safe` and `raw_replacement_safe` preserve the
same allowance R (with environment stage r <= R).

`SubstitutedFieldResources` derives the all-original-reductions profile

```
H(R,M) = tower(R+1, 2*M*M+2)
```

when the input field and every substitution image have at most M nodes.
`hereditary_field` constructs the actual normal result and its typing using
the established hereditary theorem, bounding its nodes and the exact
replacement script's expansion count by H. `raw_readback_field` bounds the
actual transported readback. `trimmed_field` preserves its readback and
bounds the pruned weak script code by

```
(8*M*M)^(3^H(R,M)).
```

Pruning is for weak readbacks; it does not preserve original strong
acceptance. If M <= tower(h,seed), seed >= 8, the profile and pruned script
bound are both <= tower(h+R+19,seed+6). In particular expanded input mass is
not used as the height of this local tower.

The field origins, recursive construction and number of such compositions
are still not bounded by original binary length L. Native original typing
and memory normalization supply this comparison; they do not supply an
object-language EA deduction. Next test retained typing-field decoration in
the existing memory calculus, and prove actual field tracking before claiming
that it bounds complete auxiliary data. The checker/producer, all sixteen
source rules, original PTS and A/C/J are unchanged.
