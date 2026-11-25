# Continue step 2 — not its endpoint

User instruction: do not stop until step 2 is finished. Actual EA bounded
soundness and literal fully relativized C^(2S) remain open. Native memory
results alone do not finish the quantitative transport contract either.

New source modules:

- MemoryContextCompletion: keep the complete declaration at each variable;
  binder extension supplies its complete annotation. Erasure is unchanged.
- MemoryContextSafety: this operation preserves ORIGINAL native rank safety
  from actual typed declaration memories. No stronger PTS rules.
- MemoryContextSubstitution: completion is monotone under pruning, commutes
  with renaming, and tracks raw substitution when source declaration payloads
  supply the image metadata. The condition is preserved under binder lifting.
- MemoryContextBounds: complete-memory size <= (E+1)*3^(input nodes).
- CertificateConvertedBetaMemory: the ACTUAL beta_packet, including argument
  conversion and final classifier, is pruned by output_memory; input_memory
  reduces to output_memory in the EXISTING memory calculus. Still need to
  relate this input carrier to all actual reachable producer states.
- MemoryFieldCoverage: keep payloads may be pruned, reassociated, reordered
  and duplicated when ALREADY present as payloads. This relation preserves
  erasure, maximum term-field size, substitution, application and passes.
  It is NOT yet a simulation of arbitrary mixed reduction/sharing histories.
  One copied payload may reduce while another retains its earlier version.
- CompletedMemoryInitialization: the actual closed binary compiler output's
  completed memory normalizes in L+4 rounds, with every descendant bounded
  by tower(6L+63,2), including supplied-tower/fixed-small-input corollaries.
  This initializes the original compiler, not yet its ready-cache decoration.

Do not add a sharing rule Keep t t <= t at arbitrary active positions. It
does not commute with application: the copied function can survive as garbage
after the representative beta-reduces. Existing-payload duplication does
commute, as proved in MemoryFieldCoverage.applied.

First unresolved operation in the memory route: binder transport retains old
and new declaration versions; classifiers and full auxiliary output coverage
must also be related. A bound on rounds_fields is not a bound on an arbitrary
raw output after mixed copying and reduction.

Test a potentially shorter scalar route before expanding sharing machinery:
separate ORIGINAL certificate typing-structure mass from equality-code mass.
All annotations, subjects, types and recursive typing premises must count;
only EqualityCode interiors get their separate code bound. Keep the original
checker/producer/source unchanged. Derive the bound for ACTUAL cached transport,
not a replacement relation or an assumed normalization history.

Candidate composition argument, not proved: if transport structure grows by
a uniform power M -> (C*M)^a(K), where K bounds the CURRENT original term's
nodes from the source normalization profile, k<=K iterations add a fixed
elementary overhead in K. Expanded proof mass must not replace K. Canonical
typed endpoint comparisons at fixed literal grade R could then bound witness
codes separately. The new classifier literal bound R+1 is independent of
certificate depth, unlike conversion-span support. Prove that side comparison
computations do not feed recursively larger classifiers into live transport.

The old cached parallel bound is useful structurally, but its coefficient
contains span_mass_bound(R_span,...); iterating that coefficient is the known
failure. A single greedy pass is NOT one original parallel step, so do not
bound the number of original parallel transports by R without a proof.
Use the actual counted source profile/step bound, keeping its tower-sized
value as an exponent or iteration count in a power recurrence, not tower height.

Next exact reads:
`cat theories/self_consistency/CertificateMass.v`
`cat theories/self_consistency/CertificateCachedParallel.v`

No axioms/admit/unsafe flags/target hypotheses, commits or changes to prior
proofs. Original sixteen-rule source, six-rule checker/producer, PTS and A/C/J
remain fixed. Prove the quantitative contract, then actual EA derives [] data.
