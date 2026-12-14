# Native resource type/list recognizer

`ResourceTypeAutomatonNative.v` is held at SHA256
`ca57f8b99242faa2611eddfdaa5224bf0d489ea4c7032a4b5ca2b703c85733a6`.
Final bounded incremental check05 exited 0 in 36 seconds, with 12 closed
assumption reports. There are 97 public declarations and 33 project sources
in the actual compiled dependency cone, all matching the live source bytes.
This is incremental evidence; joint fresh/kernel/pristine acceptance is separate.

The original PTS terms implement the seven-state resource type/list recognizer.
`checker_quote_beta` agrees on every raw tree with `ResourceTyping.typeb/typesb`,
including malformed trees. No acceptance answer is supplied to the native fold.
`CanState` has fibre U3 and motive U2. The transition and observation guard terms
have full type rank 4. Independent C1 Gen4 produces state and Boolean Can2 guards
at full type rank 7, using exact Unit3 padding and opening the output predicate
before input guard elimination.

`valid_intro` and `valid_elim` construct validity of the actual raw arrow/list-cons
constructors and recover either field validity. Both fields carry independent
Gen4 evidence. `constructor_generation` constructs Gen4 for the result; the
canonical constructor identity and initial ground/empty-list witnesses are checked.
The same `Valid which` predicate is used in both directions.

These results concern the resource type/list grammar. They do not implement
`ResourceTyping.infer`, resource-context comparison, arbitrary source analysis,
general beta transport, or consistency. The external all-raw quote agreement is
not an internal no-junk or Church-function equality theorem.

All five owned feedback stages are retained. Check01 fixed the inherited
`beta_app` inference failure by naming its intermediate. Check02 exposed an
untyped unused argument in the finite eliminator; check03 passed after annotating
it. Check04 exposed a missing Boolean binder annotation; check05 passed after
that annotation. Only inherited loadpath-remapping warnings occurred. The
isolated runner filters future, not-yet-created Dune module inventory entries;
it does not remove proof declarations or alter the original checker script.
