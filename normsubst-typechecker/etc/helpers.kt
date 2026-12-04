package ptsrk.normsubst.typechecker

import java.io.ByteArrayOutputStream
import java.io.InputStream
import java.io.OutputStream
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

private val radix = 255.toBigInteger()

fun InputStream.octet(): Int = read().also { require(it >= 0) { "Truncated term" } }

fun InputStream.rank(): Nat {
    var n = BigInteger.ZERO
    while (true) {
        val digit = octet()
        if (digit == 0) return Nat(n)
        n = n * radix + digit.toBigInteger()
    }
}

fun OutputStream.putRank(rank: Nat) {
    var n = rank.value
    val digits = ArrayList<Int>()
    while (n.signum() > 0) {
        val (q, r) = (n - BigInteger.ONE).divideAndRemainder(radix)
        digits.add(r.toInt() + 1)
        n = q
    }
    digits.asReversed().forEach(::write)
    write(0)
}

fun InputStream.readTerm(): Term = when (val tag = octet()) {
    0 -> u(rank())
    1 -> {
        var index = 0L
        repeat(4) { i -> index = index or (octet().toLong() shl (8 * i)) }
        v(Nat(index.toBigInteger()))
    }
    2 -> Term.App(readTerm(), readTerm())
    3 -> lam(readTerm(), readTerm())
    4 -> pi(readTerm(), readTerm())
    else -> throw IllegalArgumentException("Unknown term tag $tag")
}

fun Term.writeTo(out: OutputStream) {
    when (this) {
        is Term.Sort -> { out.write(0); out.putRank(rank) }
        is Term.Var -> {
            require(index.value.bitLength() <= 32) { "Index exceeds the wire field" }
            out.write(1)
            repeat(4) { i -> out.write((index.value.toLong() ushr (8 * i)).toInt()) }
        }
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

fun Term.bytes() = ByteArrayOutputStream().also(::writeTo).toByteArray()

fun Judgement.bytes() = ByteArrayOutputStream().also {
    term.syntax().writeTo(it)
    type.syntax().writeTo(it)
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
        val input = hex.parseHex("020300000100000000000700")
        val j = verify(input.inputStream())
        assertContentEquals(hex.parseHex("0007000000"), j.bytes())
        assertTrue(checkClaim((input + zero.bytes()).inputStream()))
        assertFalse(checkClaim((input + u(Nat(1)).bytes()).inputStream()))
    }

    @Test fun naturalAndIndexBoundaries() {
        val huge = BigInteger.ONE.shiftLeft(160) + 255.toBigInteger()
        for (n in listOf(0, 1, 254, 255, 256, 65_280, 65_281).map(Int::toBigInteger) + huge) {
            val term = u(Nat(n))
            assertEquals(term, term.bytes().inputStream().readTerm())
            assertEquals(NormalTerm.Sort(Nat(n)), verify(term.bytes().inputStream()).term)
        }
        for (n in listOf(0L, 255L, 256L, 0x8000_0000L, 0xffff_ffffL)) {
            val term = v(Nat(n.toBigInteger()))
            assertEquals(term, term.bytes().inputStream().readTerm())
            assertFailsWith<IllegalArgumentException> { verify(term.bytes().inputStream()) }
        }
        assertFailsWith<IllegalArgumentException> { v(Nat(BigInteger.ONE.shiftLeft(32))).bytes() }
        assertFailsWith<IllegalArgumentException> { Nat(-1) }
    }

    @Test fun rejectsIncompleteAndTrailingInput() {
        val input = lam(zero, v(Nat.ZERO))(u(Nat(9))).bytes()
        for (n in 0 until input.size)
            assertFailsWith<IllegalArgumentException> { verify(input.copyOf(n).inputStream()) }
        for (tag in 5..255)
            assertFailsWith<IllegalArgumentException> { verify(byteArrayOf(tag.toByte()).inputStream()) }
        assertFailsWith<IllegalArgumentException> { verify((input + zero.bytes()).inputStream()) }
        assertFailsWith<IllegalArgumentException> { checkClaim(input.inputStream()) }
        assertFailsWith<IllegalArgumentException> { checkClaim((input + zero.bytes() + 0).inputStream()) }
    }
}
