# Abstract certificates for implication chains

The `abstract-chain` profile exports a ground MM0 proof for every interpretation of its atoms and axioms. On a chain of 64 atoms the compact XPR7 file occupies **5,352 bytes** and its largest statement occupies **155 bytes**. The stock JVM and Wasm checkers also accepted a **41,367,522-byte** file that applies the compact proof to the literal arbitrary-model theorem. This second measurement includes the specialization and its application. [Direct compiler](chain.mjs) · [Specialization](../tests/chain-specialization.mjs)

## Public statement and source proof

Starting at the selected conclusion, follow its incoming axioms backwards. Each vertex on this path must have exactly one incoming declaration, either a seed or an implication from its predecessor. Let $k$ be the number of edges. Atom names, declaration order, outgoing branches and disconnected components do not affect the resulting iterator. A diamond with two routes into the selected conclusion falls outside the profile. The public file can be read without the proof. [Public reader](public.mjs) · [Path reconstruction](chain.mjs)

The compiler authenticates the original MMB with `mm0-c`. It replays the selected proof and each reachable earlier lemma using the checked source heap. For each unary lemma it records whether the result comes from its premise or from a particular seed, and how many primitive steps it adds. A lemma that ignores its premise replaces the incoming path with its own. The compiler checks the final seed and distance against the public path. A private lemma can package many steps. Only its summary is needed at its calls. The current public reader admits 255 atom declarations. [Source replay](nonbinding.mjs) · [Public reader limits](../nonbinding-signature.lkt)

For $X:𝒰₁$, $P:X→𝒰₂$, an endomorphism $s:X→X$, a step $h:Πu:X.\,P(u)→P(s(u))$, a starting point $x:X$ and a seed $z:P(x)$, the compact theorem concludes $P(s^k(x))$. At zero edges its proof is $z$. For a positive length, write $k$ in binary. The leading 1 starts with $f=s$ and its action $h$. Each further bit replaces $f$ by its square, followed by one more $s$ for an odd digit. The literal $(λg.\,λv.\,g(g(v)))\,f$ contains one copy of the preceding power. Its proof helper uses the previous action twice, first at $v$ and then at $f(v)$. The odd helper follows those uses by $h$. The public classifier contains the power expression with free model parameters bound at the front. Its meaning is independent of every global in the certificate. [Binary power, β-reduction and original PTS-rk typing](../rocq/theories/mm0_compiler/explicit/Chain.v)

## Specialization to independent atoms

Write $A_0,\ldots,A_k$ for the arbitrary types interpreting the path atoms, $a:A_0$ for the seed and $e_i:A_i→A_{i+1}$ for the edges. Choose $X$ to be the type of selectors taking $k+1$ rank-zero types and returning one rank-zero type. The start selector returns its first argument. The step sends a selector $u$ to the selector that applies $u$ to $T_1,\ldots,T_k,T_k$. Thus $k$ steps select the last position. [Ordinary PTS-rk terms used by the adapter](../tests/chain-specialization.mjs)

Give a selector $u$ the following invariant. For every choice of result types $T_i$ and continuations $m_i:A_i→T_i$, it yields a value of $u(T_0,\ldots,T_k)$. The seed yields $m_0(a)$. One step gives the previous invariant the shifted types and the continuations $m_{i+1} ∘ e_i$, with $m_k$ in the last slot. After the last step, choose $T_i=A_i$ and all $m_i$ to be identity functions. The result has type $A_k$. For example, on $A→B→C$ the returned value is $e_1(e_0(a))$. Every selected edge has its own realizer. The stock-checked adapter takes an arbitrary inhabitant of the compact statement as input. Its output quantifies over the original carrier, predicate, operators and axioms in declaration order. [All-length specialization and preservation of realizers](../rocq/theories/mm0_compiler/explicit/Chain.v)

## Sizes and checking work

Let $d=⌊\log_2 k⌋$ for $k>0$. The exact public statement size starts at 50 bytes. Each subsequent zero digit adds 18 bytes and each one digit adds 21. At $k=0$ it occupies 47 bytes. The two optional helper records occupy 1,095 and 1,202 bytes in full, with statements of 92 and 95 bytes. The local indices, ranks and helper references fit in one byte at every digit depth. [Canonical classifier bytes and field counts](../rocq/theories/mm0_compiler/explicit/Chain.v)

Each digit includes the preceding action proof once, the preceding power’s formation proof once, and two literal copies of that power in the final application annotation. The power and its formation proof each gain a fixed number of bytes at a digit. Closing the theorem writes nine copies of the final power across the application annotations, lambda annotations and final statement. The resulting bound on the **whole file** is $2,642+577d+46d²$ bytes. The zero-edge file occupies 289 bytes. The output is $O((1+\log(k+1))²)$ and hence $O(k+1)$. Each source edge needs its own declaration. The proof-dependent output also fits the declaration and proof budgets for this profile, since the selected path fixes the entire compact file. [Field recurrence and kernel-checked bound](../rocq/theories/mm0_compiler/explicit/Chain.v)

The sharper checker cost counts the size of each statement actually cited. This file makes $d$ abbreviated calls, all to helpers of at most 95 bytes. Thus the record-machine work is $O(n+95d)$ for a file of $n$ bytes, and its space is $O(n)$. Both are linear in the original chain input. The maximum target statement still grows with $d$ while each source axiom has constant word arity. The relation between the two executable byte checkers and the Rocq cost machine remains a separate proof obligation. [Cited-statement charges](../rocq/theories/ExplicitPTS/FileCosts.v) · [Word-RAM theorem](../rocq/theories/ExplicitPTS/WordBounds.v)

| Atoms | MMB bytes | Largest MMB statement | Compact file | Largest compact statement | File including literal specialization | Largest statement in that file |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 154 | 13 | 345 | 50 | 3,969 | 89 |
| 8 | 430 | 14 | 2,793 | 95 | 55,300 | 221 |
| 16 | 798 | 14 | 3,554 | 113 | 409,569 | 362 |
| 32 | 1,534 | 14 | 4,407 | 134 | 3,942,793 | 623 |
| 64 | 3,007 | 14 | 5,352 | 155 | 41,367,522 | 1,126 |
| 255 | 11,793 | 14 | 8,571 | 194 | — | — |

For 64 atoms, direct compilation under the original literal telescope gives 85,261 bytes with a 970-byte statement. The explicit β-paths in the 64-atom specialization occupy 40,770,892 bytes across three casts. The compact profile makes the checking work linear for this family. Shipping the literal specialization incurs the separate cost in the table. [Measured source and target fields](measurements.tsv)

## Can a shorter spelling preserve the original theorem?

The original MM0 model theorem for $k$ edges binds a carrier, a proof family, $k+1$ atom symbols, a seed and $k$ rules. The proof passes the seed through each rule in declaration order. Rocq derives its type in the original PTS-rk judgment and constructs a checked explicit entry erasing to that proof for every $k$. The statement is in β-normal form with exactly $2k+4$ outer products. All the source statements have constant word size. The theorem `no_uniform_original` proves that **every family of closed, global-free classifiers β-equivalent to these model theorems has unbounded size**. This includes presentations with arbitrary β-redexes and universe ranks. [Typed original proof and impossibility theorem](../rocq/theories/mm0_compiler/explicit/ChainInterface.v)

To see why, erase every universe rank to zero. Erasure preserves β-conversion and the number of outer products in these normal forms. For any fixed word budget, there are only finitely many closed rank-erased syntax trees. Two input lengths would therefore share one erased tree. By confluence they would share a normal form, contradicting their different numbers of products. For the iterator, counting applications of $s$ gives the same obstruction. An interface with uniformly bounded statements must use a different logical presentation or share public data through earlier entries with a verified interpretation. The tagged ground export uses distinguished axiom slots and a public check of its proof syntax. [Iterator lower bound](../rocq/theories/mm0_compiler/explicit/ChainInterface.v) · [Relative interface](tagged-unary.md)

## Reproduce the 64-atom case

From the repository root, set `build` to a directory prepared by `bash mm0-compiler/build.sh`. The two stock checker kernels can be built with `bash explicit/tools/build-kernels.sh`. Use a new directory for the fixture and a new filename for the specialized output.

```sh
d="$build/chain64"
node mm0-compiler/fixtures/ground-chain.mjs "$d" 64
"${MM0RS:-mm0-rs}" compile --strip -W "$d/chain.mm1" "$d/chain.mmb"
node mm0-compiler/compile.mjs "$build" "$d/chain.mm0" "$d/chain.mmb" last \
  "$d/compact.xpr" wasm abstract-chain explicit
node mm0-compiler/check-certificate.mjs "$build" "$d/compact.xpr" \
  --public "$d/chain.mm0" last abstract-chain
PTSRK_CHECK_MEMORY_MIB=2047 MM0_VERIFY_TIMEOUT_MS=120000 \
  node mm0-compiler/tests/chain-specialization.mjs "$build" "$d/chain.mm0" last \
  "$d/compact.xpr" "$d/literal.xpr" 64
java -Xmx1536m -jar explicit/_build/kernels/kernels.jar check < "$d/literal.xpr"
```

The optional final argument gives the audit’s output budget in MiB. The ordinary compiler and recipient retain their 1 MiB cap. The audit uses the stock elaborator to construct the map, links it to the compact proof and asks the stock Wasm checker to verify the complete file before writing it. The recorded SHA-256 for `literal.xpr` is `78186fd88199d6b0deededf1b5a201312f20d09ff9ae6d9256c3315c3f63497b`. The direct compiler itself emits XPR7 instructions without elaborating an ordinary proof term. [Adapter audit](../tests/chain-specialization.mjs) · [Direct emitter](chain.mjs)
