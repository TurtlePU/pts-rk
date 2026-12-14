# Native context operation laws

`ResourceContextOperationLaws.v` passed the pinned compiler with `-time` and the unchanged 180-second feedback cap on its first attempt: exit 0 in 7.114 seconds, four printed assumption reports closed. The exact command, compiler profile, source, source/bytecode dependency hashes, log and timestamps are retained here. The existing final fresh Analysis cache supplied 88 byte-matching dependencies; all 88 live and copied source hashes were verified again after completion. This is incremental verification, pending the coordinated fresh build/kernel/pristine audit.

The actual original-PTS programs prove:

- `append_right_unit`: for arbitrary native `G` and `Context G`, produce `Append G Nil G`. Its complete type is sorted at U10.
- `append_left_context`, `append_right_context`, `append_result_context`: for arbitrary native `Append G D H`, produce `Context G`, `Context D`, and `Context H`, respectively. Their complete types are sorted at U11.

All four programs open the output algebra before folding the input graph. Every fold motive stays at U4; no cumulativity, eta conversion, quoted-input restriction, computed output premise or output-validity assumption is used. The existing ordered occurrence-list representation and all accepted graph definitions are unchanged. These are operation-graph closure programs, not a data-valued append function or a no-junk theorem about arbitrary native inhabitants.

Public names are each program, its `_type`, `_typed`, and `_type_sorted`; the source also exports a common endpoint-indexed projection implementation. No prior proof source, Dune file or handoff was edited by this worker. No failed/timeout stage exists for this module. The attached tool session was retrieved; the manifest records a subsequent retrieval/status confirmation, not an invented exact first retrieval timestamp.
