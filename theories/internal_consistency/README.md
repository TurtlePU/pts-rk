# Checking the internal consistency witness

Theorem 1 constructs a closed annotated PTS-rk term `t` and its type `K`. The construction proves `⊢ K : 𝒰 3` and `⊢ t : K`. For any proof number `p` and trace `w` that the published checker accepts as a derivation of Bottom, it produces a closed `u` with `⊢ u : K → Bottom` and `⊢ u t : Bottom`. Both judgments use the original ranked typing relation and the same witness `t`. [Paper](../../internal-consistency/PTSrk_internal-consistency.pdf) · [Annotated syntax and typing rules](kernel/) · [Certificate and byte checker](../../internal-consistency/certificate/)

| Rocq declaration | What it provides |
| --- | --- |
| [DirectWindowSource.Export.formed and typed](rocq/DirectWindowSource/Export.v) | The terms `K` and `t`, with both typing derivations. |
| [DirectConstructiveWindow.DirectStatement.positive, actual_search and contradiction](rocq/DirectConstructiveWindow/DirectStatement.v) | The typing of `t`, a verified ledger for each pair `p,w`, and the two typing judgments for an accepting pair. These signatures have no classical premise. |
| [DirectConstructiveWindow.Endpoint.refuter and application](rocq/DirectConstructiveWindow/Endpoint.v) | The constructive refuter and its application to `t`. |

## Build the proof

Use OCaml 4.14.2, Rocq Core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2 and GNU Make. Activate that switch and run the following in this directory.

```sh
make -j4 constructive
make check-constructive
```

The first command builds the constructive theorem from the packaged sources. The second runs the independent Rocq kernel checker on its dependency closure. To compile and check the modules cited throughout the paper, run

```sh
make -j4 paper
make check-paper
```

The [source index](checks/paper-sources.tsv) lists all 55 cited Rocq files with their original path, packaged path, logical module name and SHA-256. These roots reach 5,565 project sources. The Makefile computes dependencies with `rocq dep`; `kernel/` has logical prefix `PTSrk`, and `rocq/` preserves the other logical paths. Reduce `-j4` if memory is limited.

The [earlier H/R proof and its original build instructions](https://github.com/akuklev/pts-rk/blob/00bdbb707703cfbee38e2aea529a7eae8d9c9ff6/theories/internal_consistency/README.md#earlier-hr-proof) and [Pakhomov companion sources](https://github.com/akuklev/pts-rk/tree/64f994f244d57f1be7ad0d3ea324430fe95e4683/theories/internal_consistency/pakhomov) remain in the archive.
