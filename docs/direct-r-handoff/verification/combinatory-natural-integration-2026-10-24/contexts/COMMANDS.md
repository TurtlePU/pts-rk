# Normal context adequacy — 24 October 2026

Final source: `theories/CombinatoryLogic-rk/agda/NormalizedContextAdequacy.agda`,
307 lines, SHA256
`1f361db813062620e5da4999eb639deecea551ffb94deba4ea2516220f56df57`.
No pre-existing proof source was changed by this worker.

Pinned Agda 2.8.0-3d04bac, Cubical v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Each attempt copied all current
Agda sources into its own fresh directory, isolated `AGDA_DIR` and
`XDG_DATA_HOME`, and checked the complete import closure with `--safe`,
`--no-default-libraries`, `--ignore-interfaces` and a 2 GiB RTS heap cap.
Cubical mode came from source pragmas, not a global compiler switch.

Live scratch: `/tmp/pts-rk-context-adequacy.bG5krz`. Exact commands and
environments are in each attempt's `command.txt`; `check.sh` is the byte-exact
driver used for all six attempts. The commands actually invoked were
`bash /tmp/pts-rk-context-adequacy.bG5krz/check.sh NN`, for NN=01 through 06.

| Attempt | UTC start–end | Exit | Result |
| --- | --- | --- | --- |
| 01 | 05:38:37–05:39:23 | 42 | Wrong dependent path in representation uniqueness; seven unsupported-indexed-match warnings. |
| 02 | 05:39:40–05:40:27 | 42 | Ambiguous implicit Sigma families in scoped-term equality; the same seven warnings. |
| 03 | 05:41:12–05:41:59 | 0 | Exact normal-context adequacy and sethood; zero warnings. Total context views remove the unsupported matches. |
| 04 | 05:42:30–05:43:17 | 42 | New arbitrary-context normalization left source contexts implicit in two lifted identity maps; zero warnings. |
| 05 | 05:43:33–05:44:19 | 0 | Arbitrary-context normalization and dependent computation/typing regressions; zero warnings. |
| 06 | 05:44:31–05:45:19 | 0 | Final source, including the exact normal-fibre isomorphism; zero warnings. |

Every attempt retains its byte-exact log, source snapshot, source manifest,
exact command, start/end and numeric exit. No attempt was interrupted or
overlapped. Source edits during an earlier check affected only the workspace,
not that attempt's frozen copied source. The archive contains neither full
source trees nor compiled interfaces/caches. `archive.sh` copied every payload
with a byte comparison, verified the final snapshot against the live source,
checked whitespace, and generated `archive.sha256`.

## Checked results

- Native context decidable equality and sethood; injectivity of decoding the
  genuine IR `Con` into `Σ n. Context n`. Sort-rank uniqueness ensures that
  rank parameters and truncated derivations introduce no duplicate contexts.
- `con-discrete` and `con-isSet`, without a context quotient or assumed
  set-truncation constructor.
- Exact `normal-context-iso` between `Con` and original native contexts whose
  declarations are normal and which are merely originally well-formed.
  `Representation` fibres are propositions, so `represent-mere` needs no
  chosen derivation or choice principle.
- `normalize-context` recursively normalizes every original well-formed
  telescope. Explicit typed identity substitutions preserve and reflect the
  ORIGINAL `Typ Γ t A` while retaining the exact subject and type syntax.
- `context-normal-iso` identifies normal-term fibres before and after context
  normalization, leaving their stored terms unchanged definitionally.
- A dependent two-declaration context with a reducible first declaration
  normalizes by `refl`; typing transport is checked in both directions.

## Boundary

This normalizes dependent native telescopes using the existing native
normalizer; it is not binder-free syntax, a literal independent-QIIRT
interpretation, or a Church compiler. Exact equality of decoded normal
contexts is distinct from conversion of arbitrary contexts. No theorem
asserts judgmental proof-witness independence of the whole normalization
record or a smaller total implementation. No Rocq/MM0/full-CI check was run
by this worker; the root's aggregate check is separate.
