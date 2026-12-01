package ptsrl.pointfree.typechecker

import java.io.ByteArrayOutputStream
import java.math.BigInteger
import java.util.HexFormat
import kotlinx.collections.immutable.toPersistentList

fun main() {
    checkIdentityEncoding()
    val hex = HexFormat.of()
    val seen = mutableSetOf<String>()
    fun sample(input: ByteArray): String {
        val key = hex.formatHex(input)
        val answer = checkBytes(input)?.let(hex::formatHex) ?: "!"
        if (seen.add(key)) println("$key:$answer")
        return answer
    }

    // Keep each test input beside its independently computed kernel judgement.
    class Case(val input: ByteArray, val expected: Judgement?)
    fun test(case: Case): String {
        val answer = sample(case.input)
        val expected = case.expected?.let(::encode)?.let(hex::formatHex) ?: "!"
        check(answer == expected) { hex.formatHex(case.input) }
        return answer
    }
    fun leaf(tag: Int, ranks: List<Nat>, judgement: Judgement): Case {
        val bytes = ByteArrayOutputStream()
        bytes.write(tag)
        for (rank in ranks) {
            bytes.write(rankDigits(rank))
            bytes.write(0)
        }
        return Case(bytes.toByteArray(), judgement)
    }
    fun universeCase(rank: Nat) = leaf(1, listOf(rank), u(rank))
    fun sort(n: Int) = universeCase(Nat(n))
    fun row(tag: Int, ranks: List<Nat>) =
        leaf(tag, ranks, catalogue[tag - 2].instantiate(ranks.toPersistentList()))
    fun scheme(tag: Int, vararg ranks: Int) = row(tag, ranks.map(::Nat))
    fun app(f: Case, vararg xs: Case) = xs.fold(f) { function, argument ->
        val expected = try {
            function.expected?.let { fn -> argument.expected?.let { x -> fn(x) } }
        } catch (invalid: IllegalArgumentException) {
            null
        }
        Case(function.input + argument.input + 0.toByte(), expected)
    }

    check(pages(65_536) == 1L && pages(65_537) == 2L)
    check(pastEnd(512, 0xffff_ffffL - 512) == 0xffff_ffffL)
    check(runCatching { pastEnd(512, 0x1_0000_0000L - 512) }.isFailure)
    val huge = Nat(BigInteger.ONE.shiftLeft(80))
    val prev = Nat(255)
    check(compareBytes(rankDigits(prev), rankDigits(successor(prev))) < 0)
    check(productRank(prev, huge) == huge)
    check(equalAt(Term.Sort(huge), Term.Sort(huge), Nat.ZERO))
    println(hex.formatHex(domainBytes()))
    println(hex.formatHex(rowBytes()))

    val patterns = listOf(0, 1, 254, 255, 256, 65_280).map(::Nat) + huge
    val leaves = listOf(sort(0)) + catalogue.mapIndexed { i, entry ->
        row(i + 2, (1..entry.fields).map { Nat.ZERO })
    }
    for (f in leaves) for (x in leaves) test(app(f, x))
    for (offset in patterns.indices) {
        test(universeCase(patterns[offset]))
        for ((i, entry) in catalogue.withIndex()) {
            val ranks = (1..entry.fields).mapIndexed { j, _ -> patterns[(offset + j) % patterns.size] }
            check(test(row(i + 2, ranks)) != "!")
        }
    }
    val zero = sort(0)
    val id = app(scheme(13, 0), zero)
    check(test(app(id, sort(7))) == "0007000000")
    check(test(app(app(scheme(13, 0), sort(7)), sort(7))) == "!")
    val product = app(scheme(2, 0, 0), zero, id)
    check(test(product) == "0400000100000000000100")
    val k = scheme(20, 1, 0)
    val motive = app(k, scheme(6, 0, 1), zero, scheme(15, 0))
    val branch = app(k, scheme(14, 0), zero, scheme(13, 0))
    val s = app(scheme(38, 0, 0, 1), zero, scheme(5, 0, 0), motive, branch, scheme(5, 0, 7), sort(2))
    check(test(s) == test(app(scheme(13, 0), sort(7))))
    check(test(app(s, zero)) == "!")
    val expand = app(scheme(7, 0, 0), zero)
    val short = app(scheme(13, 1), scheme(6, 0, 0))
    check(test(expand) != test(short))
    val domain = app(scheme(2, 0, 0), zero, app(expand, scheme(5, 0, 0)))
    check(test(app(scheme(13, 1), domain, id)) == test(id))
    for (n in s.input.indices) sample(s.input.copyOf(n))
    for (tag in 0..255) check(sample(byteArrayOf(tag.toByte())) == "!")
    for (bad in listOf("01ff", "0200", "010000", "01000100", "0100010000", "010000ff"))
        check(sample(hex.parseHex(bad)) == "!")
}
