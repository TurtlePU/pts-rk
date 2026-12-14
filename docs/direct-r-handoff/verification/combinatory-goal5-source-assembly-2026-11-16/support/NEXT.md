# Step 2 continues: generated queries, then actual EA deductions

Five new modules now bound ALL actual initial auxiliary memories in ORIGINAL
binary length, without any auxiliary proof-depth assumption:

* NormalizedScopeStructure: scopes <= root scope + original constructor count;
  count <= retained memory; renaming/lookup/classifier scopes. Lookup renames an
  original declaration directly, never an already-expanded weakened output.
* NormalizedAssemblyBounds: cap R h=tower h (R+128). Actual classifier memory
  costs R+280 height; readback costs 2R+297. Full Horn reconstruction from
  scopes/fields adds R+264 with the same seed.
* NormalizedCodomainAssembly: normal application codomain memory costs 2R+297
  from ORIGINAL PB and raw Pu memories, using the constructed single memory
  environment and composed coverage. Expanded normal argument memory is not
  recursively charged.
* NormalizedSyntaxAssembly.syntax_memory: actual P:typ G t T memory <=
  cap R(h+(4R+1000)*nodes t), assuming support R, root scope <=cap R h and
  actual ambient context memory <=cap R h. Recursion is along raw t only.
* NormalizedSourceAssembly: context normalization costs (6R+1313)*original
  context mass; compressed_packet_memory/binary_packet_memory bound actual
  context, subject and raw-type classifier memories by
  tower(12L^2+1315L+126,2), L ORIGINAL binary length. Initial source support
  is obtained from original context/term fields and rank compression, not
  numeric-rank<=bitlength. Existing all-source coverage supplies existence.

These are initial witness bounds, NOT all-query bounds. Applying syntax_memory
to an expanded reduct would make a tower-sized syntax length into tower height
and is insufficient. Do not claim actual EA derivation, all construction work,
complete stage 2, or even all generated query fields yet.

## Next proof direction

A draft _build/consistency-source-assembly-20261116/raw-renaming-draft.v removes
normal-subject restriction from literal lean-memory renaming. Fuel uses original
typ_size only for termination; it does not enter resource heights. Check it in a
NEW workspace/baseline after this acceptance, preserving all accepted proofs.

The desired invariant must preserve a single INITIAL non-erasing memory budget
across repeated actual reductions/substitutions. Current RawFieldBounds proves
one raw substitution from a descendant-node budget; iteration of its numerical
bound at each reduction is insufficient. Existing normal-result covers permits
sharing but bounds FIELDS and SCOPES, not total nodes. Consequently mere normal
result coverage is not automatically enough to bound all intermediate fields.

A promising stronger construction (not yet proved): restrict duplicate-payload
coverage to NORMAL payloads. Then arbitrary reductions can be simulated without
independently reducing duplicate nonnormal copies. Any existing covers proof
with NORMAL target can be converted to this restriction: covered_normal makes
all intermediate sources normal, including the duplicate's payload. Thus the
accepted hereditary/readback/composed coverage results remain useful.

For raw substitution, construct an actual memory reduct of the substituted
input that covers the raw output with only normal payload duplication. Raw core
children are handled structurally, stored normal metadata by accepted composed
coverage. Administrative Keep propagation requires care: canonical P=pass(lean P)
for normal P, whereas lean P itself may still have administrative redexes. One
option is an auxiliary representation with raw syntax core and canonical normal
metadata, proved to be an actual reduct of lean P; raw subject erasure remains
unchanged. Do not assume the representation/simulation works without proof.

A raw variable-image invariant should retain the existing resource
Keep(mu i, memory_replace mu(embed(G!!i))). For single substitution mu uses the
actual raw argument memory; older variables are bare variables. Under a binder,
fresh variable coverage comes from normalization of the substituted declaration;
old-image coverage uses literal RAW lean renaming. Existing RawEnvironment gives
all raw and normal typing/readback data; no new source assumption is needed.

An alternative normal-result-only proof can be explored, but must explicitly
solve the loss of intermediate-field/node bounds under arbitrary sharing; avoid
restarting the source recurrence on enlarged proof/syntax sizes.

After all-query F/K bounds, compose local finite Horn code/work construction,
including candidate enumeration and validation, existing original producer/
transport/reachability bounds, and supplied-tower comparison. Then build actual
ElementaryArithmetic.derives [] bounded soundness and literal fully relativized
C^(2S). Those deductions, not native truth or finite-table existence, finish step 2.
