# XPR7 certificates

XPR7 encodes an ordered list of closed PTS-rk judgments with their typing and conversion evidence. The checker reads one certificate from standard input. The elaborator can write it directly into a pipe.

| Field | Bytes | Encoding |
|---|---:|---|
| Title line | 36 with LF | ASCII `Explicit PTSrk Proof Certificate v7`, followed by LF (`0a`) |
| Entry count | 1, 2, 4, 8 or 16 | Nat |
| Constructor tag | 1 | Ordinary term 0–5, proof instruction 0–7, end of proof 8 |
| Universe rank, local or global index, reduction mark | 1, 2, 4, 8 or 16 | Nat |

The elaborator emits LF. The checkers accept LF or CRLF. The first byte after LF belongs to the binary entry count.

## Nat fields

Number the bytes of each field starting at 1. At positions 1, 2, 4, 8, 16, … the high bit says whether another group follows. A zero ends the field at that byte. A one extends it to the next power of two. Concatenate the seven low bits of each marked position and all eight bits of every intervening byte, most significant first.

Writers use the shortest encoding. Readers reject longer representations of the same value and truncated fields. The width rule continues indefinitely. The implementations support magnitudes through 2⁶³−1 and signal overflow above this limit. A continuation at position 16 already exceeds the supported range for a canonical field.

| Bytes | Payload bits | Values within the implementation limit |
|---:|---:|---|
| 1 | 7 | 0–127 |
| 2 | 14 | 128–16,383 |
| 4 | 29 | 2¹⁴–2²⁹−1 |
| 8 | 60 | 2²⁹–2⁶⁰−1 |
| 16 | 123 | 2⁶⁰–2⁶³−1 |

| Value | Bytes emitted |
|---:|---|
| 127 | `7f` |
| 128 | `81 00` |
| 16,384 | `80 80 80 00` |
| 2⁶³−1 | `80 80 00 80 00 00 00 80 ff ff ff ff ff ff ff 7f` |

## Entry layout

Each entry is a sequence of proof instructions, byte `08`, then one ordinary prefix term giving the claimed classifier. Registers for earlier entries are numbered from zero. EOF follows the declared entries. To migrate an older explicit certificate, re-elaborate its ordinary input in the current native format.

A proof instruction takes its operands from the top of a stack of completed subproofs. The table lists them in emission order, oldest first. Each instruction replaces those operands with one proof. A leaf has no operands. The end byte requires exactly one proof. The checker reads the classifier, verifies the proof in the empty context, and makes the statement available to later entries.

| Tag | Raw term fields (prefix) | Proof operands (already emitted) | Fields after proof opcode |
|---|---|---|---|
| 0, universe | Rank | — | Rank |
| 1, variable | De Bruijn index | — | De Bruijn index |
| 2, application | Function, argument | Function, argument | Raw domain, raw codomain₊ |
| 3, lambda | Domain, body₊ | Domain, body₊ | Raw body type₊ |
| 4, product | Domain, codomain₊ | Domain, codomain₊ | — |
| 5, global | Earlier entry index | — | Earlier entry index |
| 6, cast | — | Subject, target-type formation | Source path, target path |
| 7, abbreviated application | — | Argument | Earlier product entry index |

The subscript ₊ marks a child under one more binder. Tags 0–5 and 0–7 are respectively the ordinals of `Term::tags` and `Proof::tags`. The grammar of each field determines whether a byte is a tag, a path flag, or part of a number.

A path begins with its raw starting term. For each contraction write byte `01`, the zero-based **preorder node index** of the redex in the previous term, and the full raw result. Byte `00` ends the path. Readers accept any nonzero continuation byte. Both paths of a cast must reach the same literal term.

For example, the LF-terminated certificate for 𝒰₀ : 𝒰₀ occupies 42 bytes. Its six bytes after the title are:

```text
01          entry count
00 00       proof of universe 0
08          end of proof
00 00       claimed universe 0
```

A writer deriving 𝒰₇ can emit `00 07` before seeing its claimed classifier. For 𝒰₀ it appends `08` and the classifier. For (λx:𝒰₀.x) 𝒰₀ it appends the formation proof of that expression and a cast with a zero-step source path and a one-step target path. It then writes `08` and the literal classifier. Both choices preserve the entire subject prefix. Application annotations likewise follow their two operands, and a writer can start a reduction path before it knows its length.

The elaborator reads the normsubst wire with `Term.readNative(s)`. This reader and the XPR7 reader `Term.read(s)` build the same written terms. The subject precedes the classifier. Both are prefix trees with one-byte tags 0–4. A universe rank and a variable index each use the Nat encoding above. Each binary constructor carries its two annotated children. The elaborator's one-entry output preserves both the literal classifier and the term obtained by erasure, including every lambda domain.

## Module interface

The command-line checker consumes stdin sequentially. On the JVM, the `Term.read(s)`, `Path.read(s)` and `Proof.read(s)` companion methods each leave the `DataInputStream` at the field following the decoded value. Tags use `readUnsignedByte()`. All natural-number fields use `readNat()`. The verifier checks scope, typing and conversions on those values. The Wasm checker exports `checkStdin()` and imports `stdin.read(offset, capacity) → count`. The host writes up to `capacity` bytes at `offset` in exported linear memory and returns the count, with zero at EOF. The checker keeps up to one 64 KiB page of input, retains a partial field across refills and grows the statement and binder tables as needed.

For the preloaded checker and the elaborator, before copying input bytes, call `ensure(ceil(byteLength / 8))` on the module. For chunked preloading, pass the cumulative word count before each append. The first byte goes at offset zero in the exported `memory`. Obtain a fresh view of `memory.buffer` after any call that may grow memory, including `elaborate`. The checker exports `check(byteLength)`, returning 1 on acceptance. The elaborator exports `elaborate(byteLength)`, returning the byte offset of the result, and `outputSize()`, giving its length in bytes. Copy the result before loading the next input. Each entry point resets its scratch state. A failed requirement traps. The host runner reports malformed data with exit code 1 and arena or stack exhaustion with exit code 2. A resource failure gives no decision on the judgment.

The Wasm command-line elaborator calls `elaborateStdin()`. Its host supplies `stdin.read(offset, capacity) → count` and `stdout.write(offset, count)`. The write callback consumes all the bytes synchronously or signals an I/O failure. The streaming entry refills one 64 KiB input page. It encodes each output field in a 40-byte transfer area and calls the write callback immediately. The preloaded entry constructs the same proof tree, then writes the complete tree into its caller’s result buffer. The command-line entry writes each completed rule with its premises already on stdout. Both entries require the two imports at instantiation. Both Wasm arenas can grow to 32,767 pages.

On both command lines an invalid suffix can follow a proof prefix already visible on stdout. The producer exits unsuccessfully in this case. It checks the claimed type and exact end of input before writing the proof terminator and classifier. Both elaborators decode the complete subject before deriving it. The [live pipe test](tests/streaming.py) withholds the classifier until the subject proof arrives. A second case supplies an ill-typed application and checks that stdout contains exactly the child proofs emitted before the failing rule.
