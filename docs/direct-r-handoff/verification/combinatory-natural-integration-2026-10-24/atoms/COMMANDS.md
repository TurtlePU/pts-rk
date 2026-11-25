# Dependent native atoms — 24 October 2026

Worker scope: one new safe Cubical module, NativeCombinators.agda (308 lines).
No existing source, aggregate, Dune configuration, documentation or index
entry was edited by this worker. The parent owns integration and exposition.

The annotated native K/P/S realizations have original Typ derivations for
every rank parameter and ambient context, exact declared universe ranks,
forward saturated beta equations with arbitrary arguments, normality of
terms and types, typed-normal carrier values and literal substitution
invariance. The STelescope namespace supplies seven exact native typing
certificates corresponding to the intended S-template guards, along with
declaration sorting and well-formed telescope construction. These are NOT
by themselves an interpretation of the QIIRT, nor inhabitants of its literal
Template.Guards family. No typing rule or beta relation was changed.

## Exact verification

All commands ran from /Users/akuklev/air/pts-rk. The worker directory is
/tmp/pts-rk-native-combinators.7YEQjO. Its driver is copied byte-for-byte here.
The command for each attempt is:

```sh
bash /tmp/pts-rk-native-combinators.7YEQjO/check.sh NN [fresh]
```

Only attempts 01 and 07 supplied `fresh`. Each NN.command.txt records the
fully expanded Agda invocation; NN.source.agda is that attempt's immutable
module snapshot. The driver copies sources to its own tree, isolates data
and configuration, and checks with --safe --no-default-libraries. Fresh
checks additionally use --ignore-interfaces. Every invocation has a 2 GiB
heap cap. Version: Agda 2.8.0-3d04bac, Cubical v0.9 commit
b150186d2544e7efeddd31e5d14a8b9ecbb100f7. No global --cubical override.

| Attempt | Start UTC | End UTC | Exit | Result |
| --- | --- | --- | --- | --- |
| 01 fresh | 05:36:53 | 05:37:08 | 42 | Imported multiplication clashes with local application notation. |
| 02 | 05:37:13 | 05:37:13 | 42 | Missing closing parenthesis in S sorting derivation. |
| 03 | 05:37:25 | 05:37:26 | 0 | Original typing and exact sorting pass. |
| 04 | 05:38:05 | 05:38:06 | 0 | Forward beta equations and atom normality pass. |
| 05 | 05:39:33 | 05:39:58 | 42 | Six uninferred scope indices in normality proof arguments. |
| 06 | 05:40:21 | 05:40:24 | 0 | Full module passes with explicit scope indices. |
| 07 fresh | 05:41:05 | 05:41:50 | 0 | Final source and full import closure pass, zero warnings. |

No attempt was interrupted, overlapped, or checked with safety disabled.
All logs, exact commands, timestamps, numeric statuses, module snapshots
and copied-source checksum manifests are archived without trimming. No
compiled interfaces, compiler data or complete source trees are archived.

Final source SHA256:
697917ca085360a653b15d5f909ccb5b1f8c7d20e9dde531b94af3f3cba1b6d2.
The archived final snapshot was compared byte-for-byte with the live source.
This is an Agda worker check, not a Rocq/MM0 or full repository CI audit.
