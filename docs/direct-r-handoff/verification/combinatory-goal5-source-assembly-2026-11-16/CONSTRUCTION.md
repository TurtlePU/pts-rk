# Initial auxiliary memory in original binary length

Actual initial context, subject and raw-type classifier memories now have the
bound tower(12L²+1315L+126,2), where L is original binary source length. This
covers every actual witness, using proved syntactic uniqueness; existing source
coverage supplies their existence. It does not assume a small auxiliary proof.

The proof first bounds renaming/lookup/classifier scopes from ORIGINAL input
constructor counts. Complete finite Horn reconstruction turns field and scope
bounds into actual memory bounds with fixed rank-dependent height overhead.
Raw readback and application codomain assembly reuse original raw memories.
An induction on original raw syntax costs (4R+1000) per node; normalization of
original context declarations costs (6R+1313) per original context node. Rank
compression supplies R=2L. Absorbing the seed into height gives the stated bound.

The endpoint is unchanged. These native results do not prove bounded EA
soundness or literal C^(2S). All generated queries must retain a SINGLE original
source bound; reapplying the syntax theorem to expanded reducts would be an
invalid tower-height estimate. Full candidate enumeration/validation and
producer construction work also remain. [Next proof](support/NEXT.md).
[Fresh verification](CHECKS.md).
