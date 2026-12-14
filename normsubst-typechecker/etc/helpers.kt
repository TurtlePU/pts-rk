package ptsrk.normsubst.typechecker

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.EOFException
import java.io.ByteArrayOutputStream
import java.io.InputStream
import java.math.BigInteger
import java.util.HexFormat
import kotlin.test.*

@JvmInline
value class Nat(val value: BigInteger) : Comparable<Nat> {
    constructor(n: Int) : this(n.toBigInteger())
    init { require(value.signum() >= 0) { "Negative natural number" } }
    companion object { val ZERO = Nat(0) }
    override fun compareTo(other: Nat) = value.compareTo(other.value)
    operator fun plus(n: Int) = Nat(value + n.toBigInteger())
    operator fun plus(n: Nat) = Nat(value + n.value)
    operator fun minus(n: Int) = Nat(value - n.toBigInteger())
    override fun toString() = value.toString()
}

fun DataInputStream.readNat(): Nat {
    val first = readUnsignedByte()
    if (first < 128) return Nat(first)
    var n = (first and 127).toLong()
    var end = 2
    var bits = 7
    var previous = 7
    for (pos in 2..16) {
        val b = readUnsignedByte()
        val boundary = pos == end
        val width = if (boundary) 7 else 8
        if (n > Long.MAX_VALUE ushr width) throw ArithmeticException("Nat overflow")
        n = (n shl width) or (if (boundary) b and 127 else b).toLong()
        bits += width
        if (boundary) {
            if (b < 128) {
                require(n ushr previous > 0) { "Nonminimal Nat" }
                return Nat(n.toBigInteger())
            }
            previous = bits
            end *= 2
        }
    }
    throw ArithmeticException("Nat overflow")
}
fun DataOutputStream.writeNat(value: Nat) {
    var n = value.value.longValueExact()
    if (n < 128) { write(n.toInt()); return }
    var length = 1
    var bits = 7
    while (length < 16 && n ushr bits > 0) { bits += length * 8 - 1; length *= 2 }
    val field = ByteArray(length)
    for (pos in length downTo 1) {
        val boundary = pos and (pos - 1) == 0
        val marker = if (boundary && pos < length) 128 else 0
        field[pos - 1] = ((n.toInt() and (if (boundary) 127 else 255)) or marker).toByte()
        n = n ushr (if (boundary) 7 else 8)
    }
    write(field)
}

fun InputStream.readTerm(): Term = DataInputStream(this).readTerm()
private fun DataInputStream.readTerm(): Term = when (val tag = readUnsignedByte()) {
    0 -> u(readNat())
    1 -> v(readNat())
    2 -> Term.App(readTerm(), readTerm())
    3 -> lam(readTerm(), readTerm())
    4 -> pi(readTerm(), readTerm())
    else -> throw IllegalArgumentException("Unknown term tag $tag")
}

fun Term.writeTo(out: DataOutputStream) {
    when (this) {
        is Term.Sort -> { out.write(0); out.writeNat(rank) }
        is Term.Var -> { out.write(1); out.writeNat(index) }
        is Term.App -> { out.write(2); function.writeTo(out); argument.writeTo(out) }
        is Term.Bind -> {
            out.write(if (kind == Binder.Lambda) 3 else 4)
            domain.writeTo(out)
            body.writeTo(out)
        }
    }
}

fun NormalTerm.syntax(): Term = when (this) {
    is NormalTerm.Sort -> u(rank)
    is NormalTerm.Bind -> Term.Bind(kind, domain.syntax(), body.syntax())
    is NormalTerm.Head -> args.fold<NormalTerm, Term>(v(index)) { f, x -> f(x.syntax()) }
}

fun Term.bytes() = ByteArrayOutputStream().also { writeTo(DataOutputStream(it)) }.toByteArray()

fun Judgement.bytes() = ByteArrayOutputStream().also {
    val out = DataOutputStream(it)
    term.syntax().writeTo(out)
    type.syntax().writeTo(out)
}.toByteArray()

fun verify(input: InputStream): Judgement {
    val term = input.readTerm()
    require(input.read() == -1) { "Trailing input" }
    return term.derive()
}

fun checkClaim(input: InputStream): Boolean {
    val term = input.readTerm()
    val type = input.readTerm()
    require(input.read() == -1) { "Trailing input" }
    return term.checkTy(type)
}

internal class HelpersTest {
    val hex = HexFormat.of()
    val zero = u(Nat.ZERO)

    @Test fun exactIdentityBytes() {
        val input = hex.parseHex("0203000001000007")
        val j = verify(input.inputStream())
        assertContentEquals(hex.parseHex("00070000"), j.bytes())
        assertTrue(checkClaim((input + zero.bytes()).inputStream()))
        assertFalse(checkClaim((input + u(Nat(1)).bytes()).inputStream()))
    }

    @Test fun naturalAndIndexBoundaries() {
        val max = Long.MAX_VALUE.toBigInteger()
        for (n in listOf(0, 1, 255, 256, 32_767, 32_768, 65_281).map(Int::toBigInteger) + max) {
            val term = u(Nat(n))
            assertEquals(term, term.bytes().inputStream().readTerm())
            assertEquals(NormalTerm.Sort(Nat(n)), verify(term.bytes().inputStream()).term)
        }
        assertContentEquals(hex.parseHex("008080ff7f"), u(Nat(32767)).bytes())
        assertContentEquals(hex.parseHex("0080810000"), u(Nat(32768)).bytes())
        assertFailsWith<IllegalArgumentException> { hex.parseHex("008000").inputStream().readTerm() }
        assertFailsWith<ArithmeticException> { u(Nat(max + BigInteger.ONE)).bytes() }
        for (n in listOf(0L, 255L, 256L, 0x8000_0000L, 0xffff_ffffL)) {
            val term = v(Nat(n.toBigInteger()))
            assertEquals(term, term.bytes().inputStream().readTerm())
            assertFailsWith<IllegalArgumentException> { verify(term.bytes().inputStream()) }
        }
        assertEquals(v(Nat(max)), v(Nat(max)).bytes().inputStream().readTerm())
        assertFailsWith<IllegalArgumentException> { Nat(-1) }
    }

    @Test fun rejectsIncompleteAndTrailingInput() {
        val input = lam(zero, v(Nat.ZERO))(u(Nat(9))).bytes()
        for (n in 0..<input.size)
            assertFailsWith<EOFException> { verify(input.copyOf(n).inputStream()) }
        for (tag in 5..255)
            assertFailsWith<IllegalArgumentException> { verify(byteArrayOf(tag.toByte()).inputStream()) }
        assertFailsWith<IllegalArgumentException> { verify((input + zero.bytes()).inputStream()) }
        assertFailsWith<EOFException> { checkClaim(input.inputStream()) }
        assertFailsWith<IllegalArgumentException> { checkClaim((input + zero.bytes() + 0).inputStream()) }
    }
}
