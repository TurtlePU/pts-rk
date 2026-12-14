# Complete auxiliary scope and finite-code bounds

Memory coverage now bounds binder scopes as well as term fields. Actual scopes
include every retained classifier and context premise and are independent of
proof choices. Readback, hereditary substitution and their composition inherit
scope bounds from the original input memory.

The finite Horn coverage theorem now derives a bounded table from three actual
maxima: grade support R, all term fields F, and all premise scopes K. It derives
readback script bounds and trims ignored payloads. Contexts, literal ranks,
indices, annotations and the substituted application codomain are all charged.
It does not assume a bound on an expanded auxiliary proof tree.

If R,K,F<=tower(h,seed), seed>=128, the local code budget is at most
tower(h+S R+108,seed+36); every actual witness memory is at most
tower(h+R+200,seed+64). Accepted shared tables are constructed. These are native
Rocq results. Original binary-source bounds for F/K, full enumeration/validation
work, all-producer composition and actual EA bounded soundness/literal C^(2S)
remain open. [Checks](CHECKS.md). [Next proof](support/NEXT.md).
