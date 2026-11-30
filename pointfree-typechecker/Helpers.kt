package ptsrk.pointfree

import java.io.ByteArrayOutputStream
import java.io.File
import java.io.InputStream
import java.math.BigInteger
import java.util.HexFormat
import collections.immutable.Default.*
import kotlin.test.*

@JvmInline
value class Nat(val value: BigInteger) : Comparable<Nat> {
    constructor(n: Int) : this(n.toBigInteger())
    init { require(value.signum() >= 0) { "Negative natural number" } }
    companion object {
        val ZERO = Nat(BigInteger.ZERO)
    }
    operator fun plus(n: Int) = Nat(value + n.toBigInteger())
    operator fun plus(other: Nat) = Nat(value + other.value)
    operator fun rangeTo(end: Nat) = generateSequence(this) { it + 1 }.takeWhile { it <= end }
    val asInt get() = value.intValueExact()
    operator fun minus(other: Nat)     = Nat(value - other.value)
    override fun compareTo(other: Nat) = value.compareTo(other.value)
    operator fun compareTo(other: Int) = value.compareTo(other.toBigInteger())
    override fun toString() = value.toString()
}

fun <T> List<T>.getOrNull(i: Nat): T? = if (i < size) this[i.asInt] else null

fun errorInCertificate(message: String): Nothing = throw IllegalArgumentException(message)

fun InputStream.rank(): Nat {
    var n = BigInteger.ZERO
    while (true) when (val digit = read()) {
        -1   -> errorInCertificate("Unterminated rank")
        0    -> return Nat(n)
        else -> n = n * 255.toBigInteger() + digit.toBigInteger()
    }
}

fun axiom(tag: Int, rank: () -> Nat): Judgement {
    val row = catalogue.getOrNull(tag - 2) ?: errorInCertificate("Unknown axiom tag $tag")
    return row.instantiate((1..row.fields.asInt).map { rank() })
}

fun verify(input: InputStream): Judgement {
    val stack = ArrayDeque<Judgement>()
    fun pop() = stack.removeLastOrNull() ?: errorInCertificate("Missing operand")
    while (true) {
        val entry = when (val tag = input.read()) {
            -1 -> return stack.singleOrNull() ?: errorInCertificate("Expected one complete term")
            0  -> {
                val x = pop()
                pop()(x)
            }
            1    -> universe(input.rank())
            else -> axiom(tag, input::rank)
        }
        stack.addLast(entry)
    }
}

class HelpersTest {
    fun bytes(hex: String) = HexFormat.of().parseHex(hex.replace(" ", ""))
    fun wire(vararg octets: Int) = ByteArray(octets.size) { octets[it].toByte() }
    fun read(hex: String) = verify(bytes(hex).inputStream())

    @Test
    fun readsDependentProduct() {
        val input  = bytes("02 00 00 01 00 00 0d 00 01 00 00 00")
        val result = input.inputStream().use(::verify)
        input.fill(0)
        val u = NormalTerm.Sort(Nat.ZERO)
        assertEquals(NormalTerm.Bind(Binder.Pi, u, NormalTerm.Head(Nat.ZERO)), result.term.eval())
        assertEquals(NormalTerm.Sort(Nat(1)), result.type.eval())
    }

    @Test
    fun rejectsMalformedCertificates() {
        for (hex in listOf("", "00", "01", "02 00", "01 00 00", "01 00 01 00", "01 00 01 00 00",
                           "01 01 ff", "02 01 00 ff", "01 00 01", "01 00 44")) {
            assertFailsWith<IllegalArgumentException>(hex) { read(hex) }
        }
        for (tag in 68..255) assertFailsWith<IllegalArgumentException> { verify(wire(tag).inputStream()) }
    }

    @Test
    fun decodesBijectiveRanks() {
        for ((digits, n) in listOf("" to 0, "ff" to 255, "01 01" to 256, "01 02" to 257, "02 01" to 511)) {
            assertEquals(NormalTerm.Sort(Nat(n)), read("01 $digits 00").term.eval())
        }
        val n = Nat("4576864843273752806655".toBigInteger())
        val ff = "ff ".repeat(9)
        assertEquals(NormalTerm.Sort(n), read("01 ${ff}00").term.eval())
        val successor = read("01 " + "01 ".repeat(10) + "00")
        assertEquals(NormalTerm.Sort(n + 1), successor.term.eval())
        assertTrue(read("0e ${ff}00") hasType successor)
    }

    @Test
    fun readsDeeplyNestedApplications() {
        val input = ByteArrayOutputStream().apply {
            repeat(4096) { write(wire(13, 0, 1, 0, 0)) }
            write(wire(1, 1, 1, 0))
            repeat(4096) { write(0) }
        }
        assertEquals(universe(Nat(256)).term.eval(), verify(input.toByteArray().inputStream()).term.eval())
    }

    @Test
    fun stopsAtTheFirstInvalidInstruction() {
        val firstApply = object : InputStream() {
            var reads = 0
            override fun read(): Int {
                assertEquals(1, ++reads, "Read past an already invalid instruction")
                return 0
            }
            override fun close() = error("The stream belongs to the caller")
        }
        assertFailsWith<IllegalArgumentException> { verify(firstApply) }
        assertEquals(1, firstApply.reads)
    }

    @Test
    fun distinctCertificatesCanHaveTheSameJudgement() {
        val direct  = read("01 07 00")
        val applied = read("0d 00 01 00 00 01 07 00 00")
        assertEquals(direct.term.eval(), applied.term.eval())
        assertEquals(direct.type.eval(), applied.type.eval())
        assertTrue(applied hasType read("01 00"))
    }

    fun arity(tag: Int) = when (tag) {
        1, in 13..16 -> 1
        2, 5, 6, 7, in 17..25 -> 2
        in 46..67 -> 4
        else -> 3
    }

    @Test
    fun applicationsAgreeWithTheChecker() {
        val atoms = (1..67).map { tag ->
            if (tag == 1) universe(Nat.ZERO) else catalogue[tag - 2].instantiate((1..arity(tag)).map { Nat.ZERO })
        }
        val types = atoms.map { it.type.eval() }
        for ((i, f) in atoms.withIndex()) for ((j, x) in atoms.withIndex()) {
            val product = types[i] as? NormalTerm.Bind
            val input   = wire(i + 1, *IntArray(arity(i + 1)), j + 1, *IntArray(arity(j + 1)), 0)
            if (product?.kind == Binder.Pi && product.domain == types[j]) {
                val parsed   = verify(input.inputStream())
                val expected = f(x)
                assertEquals(expected.term.eval(), parsed.term.eval())
                assertEquals(expected.type.eval(), parsed.type.eval())
            } else {
                assertFailsWith<IllegalArgumentException> { verify(input.inputStream()) }
            }
        }
    }

    @Test
    fun readsLargeCertificate() {
        val file = File.createTempFile("pointfree-", ".bin")
        try {
            val rank = Nat(2_147_483_647)
            val leaf = bytes("01 81 82 81 7f 00")
            val k = wire(20, 0, 0, 1, 0, 0, 1, 0, 0)
            file.outputStream().buffered().use { out ->
                fun tree(depth: Int) {
                    if (depth == 0) out.write(leaf) else {
                        out.write(k)
                        repeat(2) {
                            tree(depth - 1)
                            out.write(0)
                        }
                    }
                }
                tree(21)
            }
            val j = file.inputStream().buffered().use(::verify)
            assertEquals(35_651_573L, file.length())
            assertEquals(NormalTerm.Sort(rank), j.term.eval())
            assertEquals(NormalTerm.Sort(Nat.ZERO), j.type.eval())
        } finally {
            file.delete()
        }
    }
}
