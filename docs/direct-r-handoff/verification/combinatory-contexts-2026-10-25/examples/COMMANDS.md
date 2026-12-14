# Contextual source computation regressions

The final 80-line ContextualGraphExamples module has SHA256
`0e78ee87ac991764571db2fdb462cd32b9845e06bd1827b169127f6a75f0e67a`.
Eleven equations are proved by reflexivity: context length, open
variable, a closed nonidentity substitution's image, projection, substituted
variable, decoded variable, substituted decoded type, dependent context,
the two dependent-pair images, and the dependent variable's computed type.
The source guards are constructed with U-sub, not supplied as assumptions.

Each invocation was `bash CHECK.sh NN`, from this directory (the actual
root command used its complete repository-relative path). The driver copies
all live sources and the preceding 101-module dependency interfaces, isolates
Agda configuration/data, and checks with `--safe --no-default-libraries`.
The exact expanded commands, full copied-source manifests, tested example
and interpreter sources, timestamps and diagnostics are archived per attempt.

| Attempt | UTC start–finish, 25 October 2026 | Exit | Result |
| --- | --- | --- | --- |
| 01 | 13:44:43–13:45:05 | 42 | Missing fzero import. |
| 02 | 13:45:37–13:46:01 | 42 | Unresolved source-context/Sigma family arguments in guards. |
| 03 | 13:46:48–13:47:13 | 42 | Interval-negation notation not imported. |
| 04 | 13:47:52–13:48:14 | 0 | Final source accepted against the checked initial contextual core. |

Attempt04 is incremental acceptance, not a fresh-closure claim. The combined
fresh aggregate in the parent ledger checks these same examples against the
final frozen contextual interpreter. All existing proof bodies are unchanged.
The archive contains source/log evidence, not compiled interfaces.
