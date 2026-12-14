import java.io.DataInputStream
import ptsrk.explicit.*
import ptsrk.explicit.Term.*
import ptsrk.explicit.Typechecker.Binder
import ptsrk.explicit.Typechecker.NormalTerm

// Opening the dependent codomain preserves the written redex in the certificate.
val u0 = Sort(Nat.ZERO)
val var0 = Var(Nat.ZERO)
val identity = Lam(u0, var0)
val hiddenU = App(identity, u0)
val dependentIdentity = Lam(u0, Lam(var0, var0))
val bytes = java.io.ByteArrayOutputStream()
val out = java.io.DataOutputStream(bytes)
val elaborator = Typechecker(out)
val j = with(elaborator) { App(dependentIdentity, hiddenU).derive() }
val quietJudgement = with(Typechecker()) { App(dependentIdentity, hiddenU).derive() }
check(quietJudgement.proof == null && quietJudgement == j.copy(proof = null))
val normalU = NormalTerm.Sort(Nat.ZERO)
check(j.term == NormalTerm.Bind(Binder.Lambda, normalU, NormalTerm.Head(Nat.ZERO)))
check(j.type == NormalTerm.Bind(Binder.Pi, normalU, normalU))
check(j.writtenType == Pi(hiddenU, hiddenU))
out.writeByte(Proof.Tags.entries.size)
val emitted = Proof.read(DataInputStream(bytes.toByteArray().inputStream()))
check(emitted == j.proof)
val decorated = j.proof as Proof.App
check(decorated.domain === u0)
val evidence = with(elaborator) { hiddenU.path() }
check(evidence.start === hiddenU && evidence.steps.single().result === u0)

// A complete proof writes the same postfix instructions as the streaming derivation.
// Reusing a proof object in two positions must serialize both occurrences.
fun proofBytes(p: Proof): ByteArray {
    val result = java.io.ByteArrayOutputStream()
    val sink = java.io.DataOutputStream(result)
    with(Typechecker(sink)) { p.write() }
    sink.writeByte(Proof.Tags.entries.size)
    return result.toByteArray()
}
check(proofBytes(emitted).contentEquals(bytes.toByteArray()))
val leaf = Proof.Global(Nat(32768))
val use = Proof.Use(Nat(7), leaf)
val syntax = Global(Nat(65536))
val steps = Path(syntax, listOf(Step(Nat(32768), syntax)))
val cast = Proof.Cast(steps, Path(syntax, emptyList()), leaf, use)
val composite = Proof.Pi(Proof.Lam(use, syntax, cast), Proof.App(syntax, syntax, cast, use))
val encoded = DataInputStream(proofBytes(composite).inputStream())
check(Proof.read(encoded) == composite && encoded.read() == -1)
val checkerU = Sort(Nat.ZERO)
val writtenRedex = App(Lam(checkerU, Var(Nat.ZERO)), checkerU)
Checker().verifyAndRegisterEntry(Pi(writtenRedex, writtenRedex), emitted)

// Substituting for the head of f z exposes the lambda and contracts it under z.
val applyUnderBinder = Lam(Pi(u0, u0), Lam(u0, App(Var(Nat(1)), var0)))
val applied = with(elaborator) { App(App(applyUnderBinder, identity), Sort(Nat(7))).derive() }
check(applied.term == NormalTerm.Sort(Nat(7)) && applied.type == normalU)

// Intermediate product ranks can exceed the largest XPR7 literal.
val maxWord = Nat(Long.MAX_VALUE)
val wideRank = maxWord + 1
val rankChecker = Checker()
rankChecker.withBinder(Sort(maxWord)) {
    val sort = Proof.Sort(Nat.ZERO)
    val domain = Proof.Pi(Proof.Var(Nat.ZERO), sort)
    val underBinder = Proof.Pi(Proof.Var(Nat(1)), sort)
    check(rankChecker.verifyProof(domain, null).rank == wideRank)
    check(rankChecker.verifyProof(Proof.Pi(sort, underBinder), null).rank == wideRank)
    check(rankChecker.verifyProof(Proof.Pi(domain, underBinder), null).rank == wideRank + 1)
}

// A small shared tree can have an unfolded volume greater than a machine word.
var tree: Term = Sort(Nat.ZERO)
repeat(63) { tree = App(tree, tree) }
check(tree.volume == maxWord + maxWord + 1)
check(tree.volume - maxWord - 1 == maxWord)
check(runCatching { tree.volume.toLong() }.exceptionOrNull() is ArithmeticException)

// The lambda domain is outside its binder. Substitution lifts the free
// argument only in the body and keeps the bound occurrence at index zero.
val body = Lam(var0, App(Var(Nat(1)), var0))
val result = with(elaborator) { body.subst(Var(Nat(2))) }
check(result == Lam(Var(Nat(2)), App(Var(Nat(3)), var0)))
check(!matchesAfterWeakening(Global(Nat.ZERO), Var(Nat.ZERO), Nat.ZERO, Nat.ZERO))

// Verify already-decoded proofs without consulting any input stream.
val checker = Checker()
val stdin = System.`in`
try {
    System.setIn(object : java.io.InputStream() {
        override fun read(): Int = error("Checker tried to read stdin")
    })
    checker.verifyAndRegisterEntry(Sort(Nat.ZERO), Proof.Sort(Nat.ZERO))
    checker.verifyAndRegisterEntry(Sort(Nat.ZERO), Proof.Global(Nat.ZERO))
    val badBody = Proof.Lam(Proof.Sort(Nat.ZERO), Sort(Nat.ZERO), Proof.Var(Nat(1)))
    check(runCatching { checker.verifyAndRegisterEntry(Pi(Sort(Nat.ZERO), Sort(Nat.ZERO)), badBody) }
        .exceptionOrNull() is IllegalArgumentException)
    check(runCatching {
        checker.withBinder(Sort(Nat.ZERO)) { checker.verifyAndRegisterEntry(Sort(Nat.ZERO), Proof.Var(Nat.ZERO)) }
    }.exceptionOrNull() is IllegalArgumentException)
    check(checker.depth == 0 && checker.statementCount == 2)
} finally {
    System.setIn(stdin)
}


fun hex(s: String) = java.util.HexFormat.of().parseHex(s)

// Read exactly two native trees, with an eight-byte index and a two-byte rank.
DataInputStream(hex("018080008102040604008200ff").inputStream()).use { s ->
    check(with(elaborator) { Term.readNative(s) } == Var(Nat(0x81020304L)))
    check(with(elaborator) { Term.readNative(s) } == Sort(Nat(256)))
    check(s.readUnsignedByte() == 255)
}
// Both decoders build the same application, with the same numeric fields.
val ordinary = App(Var(Nat(256)), Sort(Nat(7)))
check(with(elaborator) { Term.readNative(DataInputStream(hex("020182000007").inputStream())) } == ordinary)
check(Term.read(DataInputStream(hex("020182000007").inputStream())) == ordinary)
for (invalid in listOf("05", "0200000500", "ff", "0180", "0081")) {
    check(runCatching { with(elaborator) { Term.readNative(DataInputStream(hex(invalid).inputStream())) } }.isFailure)
}

// Check the complete input without an output stream, including a convertible claim and EOF.
val quiet = Typechecker()
val universe = hex("0000")
val convertible = hex("0203000001000000") // (λx:U.x) U
quiet.elaborate(DataInputStream((universe + convertible).inputStream()))
for (claim in listOf(hex("0001"), convertible + hex("ff"))) {
    check(runCatching { quiet.elaborate(DataInputStream((universe + claim).inputStream())) }
        .exceptionOrNull() is IllegalArgumentException)
}

// Standard output records a failed write in the PrintStream error flag.
val stdout = System.out
try {
    System.setIn((universe + universe).inputStream())
    System.setOut(java.io.PrintStream(object : java.io.OutputStream() {
        override fun write(b: Int) = throw java.io.IOException("broken pipe")
    }))
    check(runCatching { Typechecker.elaborateStdIn() }.exceptionOrNull() is IllegalStateException)
} finally {
    System.setOut(stdout)
    System.setIn(stdin)
}

// The optional lookup returns null for every unassigned byte.
val opcodes = Proof.Tags.entries
DataInputStream(ByteArray(256) { it.toByte() }.inputStream()).use { s ->
    for (tag in opcodes) check(s.readTagOrNull(opcodes) == tag)
    repeat(256 - opcodes.size) { check(s.readTagOrNull(opcodes) == null) }
    check(runCatching { s.readTagOrNull(opcodes) }.exceptionOrNull() is java.io.EOFException)
}
// In a terminated proof, only END may follow the last instruction.
for (opcode in opcodes.size..255) {
    val proof = byteArrayOf(0, 0, opcode.toByte()).inputStream()
    val result = runCatching { Proof.read(DataInputStream(proof)) }
    if (opcode == opcodes.size) check(result.getOrThrow() == Proof.Sort(Nat.ZERO))
    else check(result.exceptionOrNull() is IllegalArgumentException)
}
DataInputStream(hex("08").inputStream()).use { s ->
    check(runCatching { s.readTag(opcodes) }.exceptionOrNull() is IllegalArgumentException)
}

// Decode U₀ : U₁ from its binary fields, then verify the resulting values.
DataInputStream(hex("0000080001").inputStream()).use { input ->
    val proof = Proof.read(input)
    val statement = Term.read(input)
    check(statement == Sort(Nat(1)) && proof == Proof.Sort(Nat.ZERO))
    check(runCatching { checker.verifyAndRegisterEntry(statement, proof) }
        .exceptionOrNull() is IllegalArgumentException)
    check(input.read() == -1 && checker.statementCount == 2)
}

// Keep all 63 magnitude bits of an index and preserve binary whitespace inside a rank.
check(Term.read(DataInputStream(hex("01898d15cf13579b6f").inputStream())) == Var(Nat(0x0123456789abcdefL)))
check(Term.read(DataInputStream(hex("00a89a417f").inputStream())) == Sort(Nat(0x0a0d20ff)))

// The term companion reads exactly one tree, leaving the following field available.
val successive = java.util.HexFormat.of().parseHex("0201010502ff")
val input = DataInputStream(successive.inputStream())
check(Term.read(input) == App(Var(Nat(1)), Global(Nat(2))))
check(input.readUnsignedByte() == 255)

// Read two terminated paths and a postfix proof consecutively from one stream.
val readerBytes = java.util.HexFormat.of().parseHex(
    "000200" +                                       // empty path starting at U₂
    "0000" + "01030001" + "ff040002" + "00" +   // any nonzero byte introduces a step
    "0102070308" + "ff")                             // Use(3, Var(2)), sentinel
DataInputStream(readerBytes.inputStream()).use { s ->
    val empty = Path.read(s)
    check(empty.steps.isEmpty() && empty.end == Sort(Nat(2)))
    val path = Path.read(s)
    check(path == Path(Sort(Nat.ZERO), listOf(Step(Nat(3), Sort(Nat(1))), Step(Nat(4), Sort(Nat(2))))))
    check(path.end == Sort(Nat(2)))
    check(Proof.read(s) == Proof.Use(Nat(3), Proof.Var(Nat(2))))
    check(s.readUnsignedByte() == 255)
}

// A continuation byte promises a mark and result.
val missingSteps = java.util.HexFormat.of().parseHex("000001")
DataInputStream(missingSteps.inputStream()).use { s ->
    check(runCatching { Path.read(s) }.exceptionOrNull() is java.io.EOFException)
}

check(Term.Tags.entries.map { it.name } == listOf("Sort","Var","App","Lam","Pi","Global"))
check(Proof.Tags.entries.map { it.name } == listOf("Sort","Var","App","Lam","Pi","Global","Cast","Use"))
