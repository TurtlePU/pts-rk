# Two hypothesis projections

Both public theorems take expression arguments `P Q: wff` and hypotheses
`P`, `Q` in that order. `first` returns the first hypothesis and `second`
returns the second. The signature has one strict provable sort and zero
term declarations, definitions, or axioms.

Use MM0 revision `0d414c0bfdaaeb7fea571895127abc1fa5a3d956`
(`mm0-rs 0.1.0`). Set `MM0_SOURCE` to that upstream checkout and put
`mm0-rs` and `mm0-c` on PATH. From the PTS-rk repository root:

```sh
f=mm0-compiler/fixtures
tmp=$(mktemp -d)
mm0-rs compile --strip -W "$f/projections.mm1" "$tmp/projections.mmb"
cmp "$tmp/projections.mmb" "$f/projections.mmb"
mm0-c "$f/projections.mmb" < "$f/projections.mm0"
cc -O2 -DBARE "$MM0_SOURCE/mm0-c/main.c" -o "$tmp/mm0-c-strict"
"$tmp/mm0-c-strict" "$f/projections.mmb" < "$f/projections.mm0"
sed -e '/^theorem first /s/> \$ P \$;/> $ Q $;/' \
    -e '/^theorem second /s/> \$ Q \$;/> $ P $;/' "$f/projections.mm0" > "$tmp/swapped.mm0"
for verifier in mm0-c "$tmp/mm0-c-strict"; do
  status=0
  "$verifier" "$f/projections.mmb" < "$tmp/swapped.mm0" || status=$?
  test "$status" -eq 255 || exit 1
done
```

Both positive checks exited 0. Swapping the conclusions gave exit 255
in both modes, with `expression mismatch` at the first theorem in the
default verifier. The `-DBARE` build omits the `Sorry` opcode and keeps
the specification parser enabled. It was built with Apple clang 21.0.0.

The stripped 139-byte MMB has SHA-256
`a996760d5829e71ff803507d873a58423a944383399abeb9ec44fbef4be33da5`.
Indices are zero-based. Offsets below are hexadecimal byte offsets in
this exact file.

| Public theorem | Index | Table entry | Argument data | Unification | Theorem statement | Proof |
|---|---:|---|---|---|---|---|
| `first` | 0 | 30 | 40 | 50–56 | 72 | 74–7b |
| `second` | 1 | 38 | 58 | 68–6f | 7c | 7e–85 |

Both proof bodies decode to `Ref 0; Hyp; Ref 1; Hyp; Ref k; End`.
The expression slots are 0 and 1. The proof slots for the hypotheses are
2 and 3. The final reference is `52 02` at 0x79 for `first` and `52 03`
at 0x83 for `second`. The top-level statement stream ends at 0x86.
