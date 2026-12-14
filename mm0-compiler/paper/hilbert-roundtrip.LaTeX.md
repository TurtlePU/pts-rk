\def\AstraDisclosureModel{GPT6.2 Astra}
\documentclass[preamble=tex/preamble.tex,authorsonlines]{markdown}
title: An exact round trip between PTS-rk and its Hilbert presentation in Metamath Zero
author:
- Alexander Kuklev:
    orcid: 0009-0004-1019-4205
    email: a@kuklev.com
    affiliation:
    - Radboud Univ. Nijmegen, Department of Software Science
- Pavel Sokolov:
    orcid: 0009-0001-6922-2870
    email: ppsokolov@hse.ru
    affiliation:
    - HSE University, Laboratory of Theoretical Computer Science
msc2020: 03B38, 03B40, 03B70, 68N18
date: December 9, 2026

:::Abstract
A proof compiler may change the representation of a proof while preserving its conclusion. We ask how much it must preserve when the conclusion itself names a term and its type. We give a constructive translation from closed typing judgments of %PTSrk{} to proofs in a fixed Hilbert theory in Metamath Zero. Reading an exported binary proof recovers the original annotated term and its type byte for byte, even when either contains a redex. Conversely, every binary proof accepted by the reference reader yields a typing judgment of the original calculus. Rocq verifies both directions. The proof separates the existence of a finite derivation from the size of its serialization. A Literate Kotlin translator and its parallel WebAssembly implementation exercise the result on independently checkable certificates.
:::

# When a typing judgment travels with its proof

A %PTSrk{} certificate consists of an annotated term $M$ followed by its proposed type $A$. A recipient checks $∅ ⊢ M : A$ using the five constructors of the calculus [@pts]. Metamath Zero (MM0) takes a different input. Its verifier checks a sequence of rule applications against a public specification [@mmzero]. To pass a certificate between these systems, we give MM0 a fixed Hilbert presentation of %PTSrk{} with a ground judgment $h(\ulcorner M\urcorner,\ulcorner A\urcorner)$. Both arguments are syntax trees. A proof of this judgment tells the recipient exactly which term to check at exactly which type.

:::Theorem[Exact round trip \RocqProof{RoundTrip.exact}] {#roundtrip}
Every closed typing judgment $∅ ⊢ M : A$ of the original %PTSrk{} calculus has a constructively obtainable finite Hilbert proof. If the generated instructions meet the operand bounds and the complete stripped MM0 binary fits in one mebibyte, the exporter produces a file from which the reader recovers the canonical bytes of $M$ followed by $A$. The file alone suffices. Decoding the bytes gives the original pair $(M,A)$.
:::

:::Theorem[Sound readback \RocqProof{RoundTrip.read_typed}] {#sound}
Whenever the reference reader accepts a file, its output is the canonical encoding of a pair $(M,A)$ satisfying $∅ ⊢ M : A$. If a requested judgment was supplied, it equals $h(\ulcorner M\urcorner,\ulcorner A\urcorner)$.
:::

The internal-consistency paper proposed %PTSrk{} as a target for proof compilers and distributed its own proof as a certificate for a small independent checker [@consistency]. The accompanying MM0 translator is written in Literate Kotlin with a parallel WebAssembly translation. For example, on the MM0 tutorial theorem `id` it emits a 308-byte subject and a 182-byte classifier. For a proof over our Hilbert theory it can recover the *original* certificate. A 46-byte example below goes through an 8,170-byte MM0 proof and returns with both copies of a reducible domain intact.

# The public judgment and the two readers

The original syntax consists of variables, universes, applications, annotated abstractions and dependent products. A universe $𝒰ᵢ$ has type $𝒰₀$. A product with domain of rank $a$ and codomain of rank $b$ has rank $\max(a+1,b)$. Bound variables use de Bruijn indices, with zero denoting the nearest binder. Quotation preserves these indices, both children of an application, and the domain as well as the body of each binder. Decoding a term at depth zero checks that each variable refers to a binder in scope %RocqDef{Ground.decode}.

The specification has 55 public axioms. Among them are rules for shifting indices, substitution, reduction, the catalogue of typed combinators and the judgment $h$. For example, to apply a function of type $Π(y:B).C$ to an argument $X:B$, the MM0 application rule takes proofs of the two typing premises and a substitution judgment giving the result of substituting $X$ into $C$. Its public conclusion names that result as the classifier. At the bottom of the construction, rule 49, `h_universe`, takes the quoted natural number $i$ and proves $h(\ulcorner 𝒰ᵢ\urcorner,\ulcorner 𝒰₀\urcorner)$ with no premises.

A **ground trace** records a rule number, a list of actual expressions to substitute for the rule variables, and an ordered list of earlier rows supplying its premises. It also records the public conclusion and the row designated as its proof. To check a row, the reader looks up its rule, checks the sorts of its actual arguments, and compares each instantiated premise with the conclusion at the indicated earlier row. Only then does it enter the instantiated conclusion as a new row %RocqDef{Ground.step}. Induction on this list gives a derivation over the reference axioms for each successfully replayed root %RocqProof{Ground.replay_sound}.

The ground reader also checks the entire ordered list of public schemas against the reference list. It compares the selected row to the public claim before decoding either argument of $h$. This order matters. An otherwise valid MM0 proof could depend on an extra axiom, or prove a different true typing judgment. A caller may additionally *pin* a judgment, meaning that the selected public conclusion must equal the caller's supplied syntax. The following interface sits one level higher, where the argument `file` consists of bytes.

```coq
Definition read pin file := match Checked.read pin file with
| Some (m,a) => NativeWire.encode m a | None=>None end.
Definition export m a (d:@typ nat RankSorts 0 ε m a) :=
  Emit.compile (projT1 (FromTyping.instructions m a d)).
```

`Checked.read` checks the binary layout and replays its proof instructions to obtain a ground trace. Its soundness theorem identifies the statement obtained from the file, the proved root, the reference schemas and the original typing derivation %RocqProof{Checked.sound}. `NativeWire.encode` then serializes the recovered pair. In particular, `read None file` has no input from which it could copy an expected subject or classifier. Two different accepted ground proofs of the same public judgment recover the same pair %RocqProof{Ground.same_judgment}.

# Constructing a Hilbert proof from native typing

## What must survive abstraction

The native typing rules allow a derivation to use a variable in a context and then discharge it by a lambda. The closed Hilbert presentation instead supplies a catalogue of rank-indexed combinators and an application rule. To pass from one presentation to the other we work temporarily in an open context $Γ$. We seek an applicative program $c$ over the catalogue whose expansion **reduces forwards** to the requested syntax $M$.

```coq
Definition represented {n} (Γ : Ctx nat n) (M : Term nat n) := exists (c : HilbertApplicative.Code n) T,
  @typ nat RankSorts n Γ (HilbertApplicative.expand c) T /\ HilbertApplicative.expand c ↠ᵝ M.
```

Here `Term nat n` is the type of annotated terms in a context of length $n$. The final conjunct says that the expansion reduces to $M$ in zero or more β-steps. This direction allows the construction to stop at a specified redex. The intermediate type $T$ in the definition may be chosen while building $c$. If $Γ ⊢ M : A$ is given, subject reduction gives $Γ ⊢ M : T$, and uniqueness of typing makes $T$ convertible to $A$. The original formation derivation for $A$ licenses conversion of the program to that particular classifier %RocqProof{Representation.at_classifier}. Applying the construction also to $A$ supplies the program witnessing formation of the requested classifier %RocqDef{Representation.from_subjects}.

## The dependent application beneath a binder

Consider the body $F\,X$ of $λ(x:A).F\,X$. In context $Γ,x:A$, suppose $F : Π(y:B).C$ and $X:B$. Both $B$ and $X$ can depend on $x$, and $C$ can depend on both $x$ and $y$. The result type of the body is $C[X/y]$. Even if the programs for $λ(x:A).F$ and $λ(x:A).X$ are known, applying a typed substitution combinator requires its two *type-family* arguments as well.

The induction therefore retains more information at an application. It carries a representable domain $D$ convertible to $B$, evidence that both are formed at the same rank, and a program for the literal family $λ(y:B).C$. This last child serves two purposes. Applying it to the same $X$ and taking one β-step recovers $C[X/y]$, so the application's classifier also has a program. Abstracting it over $x$ supplies the two-variable family needed when the whole application moves under the outer binder %RocqProof{Families.classifier}. The decorated typing tree supplies the domain and codomain children from the original derivation. Its substitution lemma transports a decorated codomain across substitution of the actual operand %RocqProof{Decoration.substitute}.

Write $D' = λ(x:A).D$ and $C' = λ(x:A).λ(y:B).C$. At ranks $a,b,c$, form the catalogue substitution combinator with successive arguments
$$
 S_{a,b,c}\; A\; D'\; C'\; (λ(x:A).F)\; (λ(x:A).X).
$$
At a fresh $x$, the domain $D'\,x$ reduces to $D$ and is convertible to $B$. Two applications of $C'$ recover the declared codomain in the context extended by $x$ and $y$. These equalities license each argument of the combinator at its declared dependent product. Contraction of the combinator and of the two operand abstractions now gives $λ(x:A).F\,X$ with the original annotation $A$ %RocqProof{Abstraction.distribute}.

For the other abstraction cases, the most recently bound variable uses identity. An older variable, a universe and a closed catalogue entry use a constant function. A reduction in the body lifts through the lambda. These cases and the application construction give abstraction by induction on the enriched program %RocqProof{Abstraction.bracket}. The analogous product construction applies the catalogue product combinator to the domain and the abstracted family. Compiling a decorated typing tree now covers its five syntax constructors. Conversion in the original derivation is accounted for when constructing the decorations and when recovering the exact classifier. Thus in any well-formed context we obtain representations of both $M$ and $A$ %RocqProof{Total.both}.

## From existence to a producer

Take the two programs obtained above. First type the classifier program at its universe in the Hilbert calculus. Subject reduction along its expansion supplies a derivation that the literal classifier $A$ is formed. This licenses typing the subject program at $A$. Subject reduction a second time gives $M:A$. At the empty context the catalogue correspondence turns this derivation into a proof of the ground atom of the 55-rule presentation %RocqDef{Search.export}. When a derivation tree is given explicitly, a traversal emits a row after the rows for its premises and identifies the last judgment by its index %RocqDef{Lower.compile}.

The original typing derivation is a proposition in Rocq. Establishing in that proposition that a Hilbert derivation exists leaves the executable producer with the task of selecting the finite data to write. A ground trace can be encoded by a natural number using finite lists and pairs. Decoding the code of a trace returns its rule numbers, actual arguments and premise references. For the fixed public judgment, the test that a candidate replays successfully and returns precisely that judgment is decidable %RocqDef{Search.decides}. Lowering a Hilbert derivation gives one candidate which passes %RocqProof{Search.candidate_exists}. Constructive search over the natural numbers therefore returns a successful candidate as data %RocqDef{Search.find}.

The producer first tries a syntax-directed proposal and checks it against the exact goal. When that fails, it uses the representation argument and constructive search. This distinction has a computational consequence. Termination follows for every closed typing. The proof gives no usable upper bound on the search time of an arbitrary input.

```coq
Definition producer : Search.producer :=
  fun M A d => match Proposal.checked M A with
    | Some p => p
    | None => Representation.from_subjects M A d (proj1 (both wf_empty d)) (proj2 (both wf_empty d))
    end.
```

:::Corollary[Equivalence at the level of judgments] {#equivalence}
For closed $M,A$, the original judgment $∅ ⊢ M : A$ holds exactly when there exists a finite reference trace that the ground reader accepts at the public judgment for $(M,A)$. This equivalence has no file-size hypothesis %RocqProof{Total.read_produced} %RocqProof{Ground.read_sound}.
:::

In Rocq the data returned by the producer have the following type. Given a typing derivation, take its computed trace for the forward implication. For the reverse implication, open the successful read and apply ground soundness. Binary representability first enters when a trace is packaged as a file.

```coq
Definition at_judgment (M A : Term nat 0) := aH (quote_term M) (quote_term A).
Definition certificate_for M A := {p : Ground.certificate |
  Ground.read (Some (at_judgment M A)) p = Some (M,A)}.
```

# From a derivation to a replayable binary

## Sharing a proof while preserving its premises

A trace may contain rows that its selected root never uses. It may also use one premise twice. The exporter traverses the premises needed for the root and saves each derived row on its first visit. The list called `order` maps a row number in the resulting proof back to its source row. It has no duplicates. Mapping the root back yields the source root. Mapping the premise indices back in each emitted call recovers the original rule, actual substitutions, and premise list *in order and with multiplicity* %RocqDef{FromTyping.certified}.

For example, one test selects row 4 of a six-row source. Row 4 uses rows 2 and 3. Row 3 in turn uses row 1 twice. The emitted order is $[2,1,3,4]$. Its third call therefore refers twice to binary row 1, and its root uses binary rows 0 and 2. Source rows 0 and 5 disappear. This gives a small example in which comparing the lists of row numbers literally would reject a correct proof. Applying the map recovers precisely the original calls %RocqProof{Numbering.agrees_exact}.

## Why an expression needs its original pointer

There is a second kind of sharing inside an MM0 proof. A theorem's unification program can save a subexpression on its first occurrence and require a subsequent occurrence to have the very same pointer. For a simple instance, take the universe rule at zero. The expression $h(u(z),u(z))$ contains two occurrences of the zero constructor. The test saves one zero, uses its reference again, and proves the instance. Replacing the reference by a second allocation of zero leaves the printed syntax unchanged, but the unifier's pointer comparison fails. Both the extracted byte reader and the upstream verifier detect this change.

The proof of replay relates the writer's expression table to the machine's allocated nodes. Each recorded expression has a physical pointer, and enlarging the heap preserves earlier pointers. On a repeated expression the writer takes its saved reference. On a new application of a symbol, it first writes the children, then allocates the parent with those very child pointers %RocqProof{Intern.expression}. A definition can give the conclusion of an earlier theorem call a spelling different from the one requested by the next call. The conversion instructions reconcile the spellings by unfolding the actual declaration and checking the resulting equality. The conversion checks operate on the actual allocated nodes %RocqProof{DeltaReplay.unfold_step}. The unification programs in the fixed tables are checked on all rule and definition templates. Instantiating their parameters with the actual arguments preserves success %RocqProof{Tables.substitution}. The proof cache still records which source row established the assertion.

Inductively, visiting a premise leaves its proved judgment on the stack and extends the heap without changing what the earlier references denote. The theorem call then checks the declaration's unifier against the actual argument pointers and the ordered premise proofs. At the selected root there is one proof of the public conclusion. This is the simulation lemma before any file-size bound enters.

```coq
Theorem certificate p m a s : Ground.read None p=Some(m,a) -> Emit.script_for Emit.bound p=Some s ->
  exists q, Machine.certificate (Ground.claim p) (rev (Emit.reversed s))=Some q /\
    Numbering.agrees p q (numbering s)=true /\ Ground.read None q=Some(m,a).
```

## Framing the file

The stripped version-1 file contains the fixed declaration tables, the unification program for the selected public statement, and the proof program. Its exact length is $7163 + |u| + |b|$ bytes, where $u$ and $b$ are the encoded statement and proof programs, each including its end instruction %RocqDef{File.size}. Reading the statement written for $M,A$ recovers both trees %RocqProof{Statement.read_write}. Reading the encoded proof instructions recovers the original instruction sequence whenever each instruction passes `Program.valid` %RocqProof{Program.read_write}.

There are two explicit checks. A symbol operand must be below 36, a theorem operand below 55 and a heap-reference operand below $2^{32}$. The allowed conversion instructions have operand zero %RocqDef{Program.valid}. The second check bounds the entire file by $2^{20}$ bytes. Neither check is needed to construct the abstract instruction sequence %RocqDef{FromTyping.instructions}. Together they allow the sequence to be written in the fixed file profile. Composing file readback with the simulation gives a byte reader operating on the same file the exporter just produced %RocqProof{Replay.compile_written}.

# Exact recovery of the annotated pair

The native wire has one tag for each of the five term constructors. An application or binder is followed by its two children in order. A variable index and a universe rank use the same unsigned big-endian encoding. The high bit at byte positions $1,2,4,8,\ldots$ requests the next group. Values through 127 occupy one byte. Ranks 255 and 256 have byte strings $[129,127]$ and $[130,0]$, respectively. The decoder descends at the current scope in the annotation and increases the scope only in the binder body. It reads a closed subject followed by a closed classifier and requires the input to end there %RocqDef{NativeWire.decode}.

Structural induction on a term, with an arbitrary suffix of unread bytes, proves that reading back a written subtree consumes exactly that subtree. For a numeric field, division with remainder splits the magnitude into groups. Reading the groups in order reconstructs their value and consumes precisely the shortest field. For a variable, the scoped decoder then recovers the original index. Applying this result twice proves the inverse law for a pair %RocqProof{NativeWire.decode_pair}. Why do the numeric fields fit? The public Hilbert statement quotes a rank or index $i$ with $i$ successor constructors. Whenever the entire file fits in one mebibyte, every such value lies inside the native 63-bit range %RocqProof{RoundTrip.pair_room}.

Here is the complete type of the forward theorem. The braces around `file` matter: the result carries a file one can actually compute. The existential `order` in its specification witnesses the renumbering of the proof. The first equation identifies the output of the exporter. The next two assert unpinned and pinned readback of that same output. The last equation identifies the two original syntax trees.

```coq
Theorem exact m a (d:@typ nat RankSorts 0 ε m a) :
  let ops:=FromTyping.code m a d in forallb Program.valid ops=true ->
  File.size (Statement.write m a) (Program.write ops)<=File.limit ->
  { file | exists order,
    export m a d=Some(order,file) /\
    read None file=Some (NativeWire.pair m a) /\
    read (Some (Search.at_judgment m a)) file=Some (NativeWire.pair m a) /\
    NativeWire.decode (NativeWire.pair m a)=Some(m,a) }.
```

Conversely, an accepted file has passed the fixed-table check and the machine has produced a derivation of its own public claim. Ground adequacy gives the original typing. The native inverse law then identifies the output bytes. This proof applies even when the file was assembled by someone else.

```coq
Theorem read_typed pin file wire : read pin file = Some wire ->
  exists m a, NativeWire.decode wire = Some (m,a) /\
    wire = NativeWire.pair m a /\ @typ nat RankSorts 0 ε m a /\
    (forall q, pin = Some q -> q = Search.at_judgment m a).
```

The equality is at the level of judgments. Different Hilbert proofs of one judgment can have different bytes, different amounts of sharing, and the same native readback. For instance, an MM0 proof of $𝒰₀ : 𝒰₀$ can invoke the universe rule alone or follow it by reflexive reduction and subject reduction. Both return the same four zero bytes.

# Checking the translation

Let $I = λ(A:𝒰₀).λ(x:A).x$ and $R=(I\,𝒰₀)\,𝒰₀$. Consider the input
$$
  λ(z:R).z \quad:\quad Π(z:R).R.
$$
Since $R$ reduces to $𝒰₀$, an implementation that normalized the annotation or the classifier could still return a well-typed certificate. Its bytes would differ. In the supplied example the original pair occupies 46 bytes. Export produces an 8,170-byte MMB. Reading it without the original pair recovers all 46 bytes. The PDF attachment contains `example/expected.bin`, `example/theorem.mm0` and `example/theorem.mmb` along with the cited Rocq sources.

The MM0 translator accepts a public specification, its binary proof and a theorem name. For general theories its output type quantifies over the interpretation of the source signature. For the tutorial `id`, for instance, the recipient supplies a formula carrier $W$, a proof family $\mathit{Pr}$, and the theory's operations, axioms and inhabitant parameter. The interpreted conclusion is $Π(A:W).\mathit{Pr}(\mathit{imp}\,A\,A)$. For the fixed Hilbert theory the specialized reader instead obtains both native trees from $h$. In both modes the final five-constructor certificate can be passed independently to the checker by normalizing substitution [@consistency].

In the Hilbert mode the Literate Kotlin and parallel Wasm front ends select the declaration and decode the MM0 proof. They share the expansion of definition records and the extracted Rocq ground checker and encoder. A third route runs the extracted Rocq byte reader directly on the MMB. With the tools configured as in `mm0-compiler/README.md`, the following commands reproduce the worked example from the attached files. The final comparison checks the original annotation as well as the classifier.

```sh
bash mm0-compiler/hilbert-reader/build.sh "$compiler_build" "$reader_build"
node mm0-compiler/hilbert-reader/read.mjs "$compiler_build" "$reader_build" \
  example/theorem.mm0 example/theorem.mmb certified --backend jvm > jvm.bin
node mm0-compiler/hilbert-reader/read.mjs "$compiler_build" "$reader_build" \
  example/theorem.mm0 example/theorem.mmb certified --backend wasm > wasm.bin
cmp example/expected.bin jvm.bin && cmp jvm.bin wasm.bin
```

Eight directly exported files and five files with independently assembled proof bodies agreed on all three readback paths. Crossed public judgments, a broken shared reference and truncated files exercised the refusal cases. The scope of the theorem and the scope of the executable can be distinguished experimentally. The native pair $𝒰₂₅₆ : 𝒰₀$ is five bytes. Its 8,212-byte MMB passes upstream verification and the extracted reference reader. The two compiler front ends refuse the unary rank expression at their depth limit of 64. The general proof-search path can likewise exceed the executable's deadline. The original Rocq audit checked 325 libraries against the pinned upstream context and all 55 marked assumption reports were closed. The updated numeric encoding and both round-trip theorems also passed a recursive kernel check against the pristine context. The Kotlin, Wasm and external-verifier paths have been tested against the reference on these inputs. Proving that they agree on every input would require an implementation-refinement theorem.

%printbibliography{}

%RocqAppendix{}

