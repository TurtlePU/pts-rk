# Diagonal construction and standard realization — incremental acceptance

Two new modules are accepted using the pinned Rocq environment and unchanged original typing. These are constructive native programs, with no new axioms and no target-validity premise.

- ResourceComparisonDiagonalConstructors: check13, exit0,318.120633s,two CLOSED reports. All29 atom constructors and the pair constructor have actual original typing at the independently defined Diagonal family.
- ResourceComparisonDiagonalRealization: check17, exit0,18.142221s,three CLOSED reports. Every external raw code A has an actual native witness at Diagonal(quote A)(old quote_zip A A). The observed result is the actual comparator applied to Down(quote A), twice, and that Zip. Original typing, agreement to the existing raw comparator, and beta equality to true are proved.

Coverage includes malformed resource-type codes because it is a structural comparison traversal. It does not assert their resource validity. It does not produce a high-rank existential diagonal witness from an arbitrary native Gen4 input, nor prove truth for every arbitrary supplied comparison trace. The diagonal family contains no truth, Trace, or generation premise; those separate native consumers belong to another worker.

The constructor source at check12 and13 is byte-identical. Check12 completed all29 computational atom checks in82.647s, then reached its180s feedback bound during kernel replay. Parent authorized one scoped360s unchanged candidate. Check13 completed atom computation82.253s/replay81.841s and pair computation70.249s/replay64.843s. No default bound, proof, or required check was weakened. All other stages use180s.

Failures retained:08 wrong old-carrier constant name;09 implicit application spine;10 symbolic-tag definitional conversion;11 full pure29-case equality exceeded180s (replaced by a proved generic named-evaluation equality);12 measured kernel replay timeout;14 local alias obstructed rewriting;15 unfinished explicit pair premise;16 unfinished conjunction packaging. Final17 closes every declaration. Exact logs retain load-path warnings.

Source/cache freeze is frozen-diagonal2.json:94 cached sources all matched live, including immutable diagonal core. Source snapshots are content-addressed once per version; one runner and each generator are included. Commands, launch/completion times, exit codes and full logs appear in check08–17. Result retrieval/freeze time is recorded in the manifest; it is distinct from process completion. These are incremental checks; parent owns the fresh build, recursive kernel check and pristine-assumption audit.

No owned checker remains. Both sources are frozen after17. No prior proof source, Dune, or live status document was edited by this worker.
