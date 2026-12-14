# Root incremental feedback archive

Retains all 21 root feedback attempts: 7 exit 0, 8 compiler/setup failures and 6
180-second timeouts, plus the separately recorded successful unchanged
NormalizationComplexity/Morphisms dependency check. Exact commands, original
paths, source hashes, outputs, process starts/completions and exits are indexed
in stages.json and artifact-index.json. No compiler or proof check was launched
by this archival task. Root's running fresh acceptance is a separate record.

Accepted milestones here: direct05 native Analysis/Arguments family formation;
direct09 sorted-lambda helper; direct13 original named instantiation;
direct15 initial constructor type formation, superseded by direct18's smaller
import cone; direct17 extended sorted/head checking; direct20 analysis-guard
type formation. The public graph/guard/constructor realization conclusions
must use the later accepted worker records where applicable. In particular,
direct19 constructor inhabitation and direct21 guard inhabitation timed out;
they are not accepted proofs. direct21 is retained by a hash-verified reference
to the existing analysis-validity worker archive, not duplicated.

The raw feedback limits and inherited loadpath warnings remain unchanged.
The sequence localized expensive full reflective checks and concrete payload
normalization; later proofs reuse original substitution, named evaluation,
application and subject reduction. The logs retain all first real errors and
failed attempts. No goal or premise was weakened to obtain accepted feedback.

There are 46 unique captured source versions. Existing source/script/log
artifacts in the four-gate and worker archives are referenced by verified hash;
new versions are stored once under versions/. No .vo/.vos/.vok cache object is
copied. Metadata seed.json/cache.json retain their exact original source and
bytecode provenance, without claiming to be a complete per-stage dependency
snapshot: the initial direct-check seed manifest was not rewritten for each
later helper update. Every target source version and check01 overlay source
is present or referenced. The final independent fresh build is the authority
for the complete final dependency closure.

Evidence limitation: most historical runner result files record process start
and completion but no separate tool-retrieval timestamp. Those timestamps have
not been invented. Root explicitly reported direct21 completion 10:13:55Z and
retrieval 10:14:46Z; its exact result file gives completion 2026-10-30T10:13:55.278234+00:00.
All attempts have terminal result records. No source/driver is changed here.
The archived note-plan is historical integration planning, not current status.
