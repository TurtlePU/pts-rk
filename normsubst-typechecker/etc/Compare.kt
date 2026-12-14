package ptsrk.normsubst.typechecker

import java.io.ByteArrayOutputStream
import java.math.BigInteger
import java.util.HexFormat
import kotlin.test.*
import ptsrk.pointfree.typechecker.Part
import ptsrk.pointfree.typechecker.Part.*
import ptsrk.pointfree.typechecker.catalogue
import ptsrk.pointfree.typechecker.eval
import ptsrk.pointfree.typechecker.rankDigits
import ptsrk.pointfree.typechecker.NormalTerm as ReferenceTerm
import ptsrk.pointfree.typechecker.Binder as ReferenceBinder
import ptsrk.pointfree.typechecker.Nat as ReferenceNat
import ptsrk.pointfree.typechecker.verify as verifyPointfree

// Two inputs are built before either checker is called. Only the catalogue
// descriptors are shared. The binder term is never obtained by reference evaluation.
private data class Sample(val raw: Term, val pointfree: ByteArray) {
    operator fun invoke(x: Sample) = Sample(raw(x.raw), pointfree + x.pointfree + 0)
}

private fun ByteArrayOutputStream.putReferenceRank(rank: Nat) {
    write(rankDigits(ReferenceNat(rank.value)))
    write(0)
}

private fun ReferenceTerm.native(): Term = when (this) {
    is ReferenceTerm.Sort -> u(Nat(rank.value))
    is ReferenceTerm.Head -> arguments.fold<ReferenceTerm, Term>(v(Nat(index.value))) { f, a -> f(a.native()) }
    is ReferenceTerm.Bind -> Term.Bind(if (kind == ReferenceBinder.Lambda) Binder.Lambda else Binder.Pi,
                                        domain.native(), body.native())
}

private fun sort(rank: Nat) = Sample(u(rank), ByteArrayOutputStream().apply {
    write(1)
    putReferenceRank(rank)
}.toByteArray())

private fun atom(tag: Int, ranks: List<Nat>): Sample {
    val row = catalogue[tag - 2]
    require(ranks.size == row.fields.asInt)
    val rule = row.rule
    fun part(p: Part, depth: Int): Term {
        fun variable(level: Int) = v(Nat(depth - 1 - level))
        fun last() = variable(depth - 1)
        return when (p) {
            Ua -> u(ranks[0])
            Ub -> u(ranks[1])
            Uc -> u(ranks[2])
            LastUniverse -> u(ranks.last())
            A -> variable(0)
            B -> variable(1)
            Bx -> variable(1)(last())
            Cxy -> variable(2)(variable(3))(variable(4))
            ITerm -> last()
            KTerm -> variable(2)
            STerm -> variable(3)(last())(variable(4)(last()))
            SType -> variable(2)(last())(variable(4)(last()))
            Family -> pi(variable(0), u(ranks[1]))
            Motive -> pi(variable(0), pi(part(Bx, depth + 1), u(ranks[2])))
            Branch -> pi(variable(0), pi(part(Bx, depth + 1), part(Cxy, depth + 2)))
            Section -> pi(variable(0), part(Bx, depth + 1))
        }
    }
    fun telescope(i: Int): Term {
        if (i == rule.domains.size) return part(rule.tail, i)
        val kind = if (i < rule.lambdas.asInt) Binder.Lambda else Binder.Pi
        return Term.Bind(kind, part(rule.domains[i], i), telescope(i + 1))
    }
    return Sample(telescope(0), ByteArrayOutputStream().apply {
        write(tag)
        ranks.forEach(::putReferenceRank)
    }.toByteArray())
}

private fun scheme(tag: Int, vararg ranks: Int) = atom(tag, ranks.map(::Nat))
private fun sort(n: Int) = sort(Nat(n))

// Replace each closed universe leaf, even inside annotations, by (λX:𝒰₀.X) 𝒰ₙ.
private fun Term.expandSorts(): Term = when (this) {
    is Term.Sort -> lam(u(Nat.ZERO), v(Nat.ZERO))(this)
    is Term.Var -> this
    is Term.App -> function.expandSorts()(argument.expandSorts())
    is Term.Bind -> Term.Bind(kind, domain.expandSorts(), body.expandSorts())
}

private inline fun accepted(block: () -> ByteArray): ByteArray? =
    try { block() } catch (_: IllegalArgumentException) { null }

private val hex = HexFormat.of()
private typealias Emit = (String, ByteArray, String?, String) -> Unit

private fun compare(emit: Emit = { _, _, _, _ -> }): String {
    var successes = 0
    var failures = 0
    var claims = 0
    fun claim(subject: Term, classifier: Term, expected: Boolean) {
        val input = subject.bytes() + classifier.bytes()
        assertEquals(expected, checkClaim(input.inputStream()))
        emit("C", input, null, if (expected) "1" else "0")
        claims++
    }
    fun compareOne(s: Sample, label: String): ByteArray? {
        val raw = s.raw.bytes()
        assertEquals(s.raw, raw.inputStream().readTerm(), label)
        val wanted = accepted {
            val j = verifyPointfree(s.pointfree.inputStream())
            j.term.eval().native().bytes() + j.type.eval().native().bytes()
        }
        val actual = accepted { verify(raw.inputStream()).bytes() }
        assertContentEquals(wanted, actual, label)
        emit("T", raw, hex.formatHex(s.pointfree), wanted?.let(hex::formatHex) ?: "!")
        if (wanted == null) {
            failures++
        } else {
            successes++
            val input = wanted.inputStream()
            val normal = input.readTerm()
            val classifier = input.readTerm()
            assertEquals(-1, input.read(), label)
            // Rechecking a readback must reproduce both original normal forms.
            assertContentEquals(wanted, normal.derive().bytes(), label)
            claim(s.raw, classifier, true)
            claim(s.raw, if (classifier == u(Nat.ZERO)) u(Nat(1)) else u(Nat.ZERO), false)
        }
        return wanted
    }

    val ranks = listOf(0, 1, 7, 254, 255, 256, 65_280, 65_281).map(::Nat) +
                Nat(BigInteger.ONE.shiftLeft(60) + 255.toBigInteger())
    fun mixed(tag: Int, offset: Int) =
        atom(tag, List(catalogue[tag - 2].fields.asInt) { ranks[(offset + it) % ranks.size] })
    val zero = sort(0)
    val allZero = listOf(zero) + (2..67).map { tag ->
        atom(tag, List(catalogue[tag - 2].fields.asInt) { Nat.ZERO })
    }
    val mixedAtoms = listOf(sort(ranks.last())) + (2..67).map { tag -> mixed(tag, tag) }
    assertEquals(lam(u(Nat.ZERO), lam(v(Nat.ZERO), v(Nat.ZERO))), allZero[12].raw)

    for (offset in ranks.indices) {
        assertNotNull(compareOne(sort(ranks[offset]), "universe $offset"))
        for (tag in 2..67) {
            val s = mixed(tag, offset)
            assertNotNull(compareOne(s, "row $tag, rank rotation $offset"))
            if (offset == 0) {
                val expanded = s.copy(raw = s.raw.expandSorts())
                assertNotNull(compareOne(expanded, "expanded annotations in row $tag"))
            }
        }
    }
    val partials = mutableListOf<Sample>()
    for ((assignment, atoms) in listOf(allZero, mixedAtoms).withIndex()) {
        for ((i, f) in atoms.withIndex()) for ((j, x) in atoms.withIndex()) {
            val applied = f(x)
            val result = compareOne(applied, "atom pair $assignment/$i/$j")
            if (result != null && assignment == 0) partials.add(applied)
        }
    }
    assertTrue(partials.isNotEmpty())
    for ((i, f) in partials.withIndex()) for ((j, x) in allZero.withIndex())
        compareOne(f(x), "continuation $i/$j")

    val id = scheme(13, 0)(zero)
    assertContentEquals(hex.parseHex("00070000"), compareOne(id(sort(7)), "identity"))
    assertNull(compareOne(scheme(13, 0)(sort(7))(sort(7)), "unequal universes"))
    val product = scheme(2, 0, 0)(zero)(id)
    assertContentEquals(hex.parseHex("04000001000001"), compareOne(product, "dependent product"))
    val k = scheme(20, 1, 0)
    val motive = k(scheme(6, 0, 1))(zero)(scheme(15, 0))
    val branch = k(scheme(14, 0))(zero)(scheme(13, 0))
    var s = scheme(38, 0, 0, 1)
    for (x in listOf(zero, scheme(5, 0, 0), motive, branch, scheme(5, 0, 7), sort(2))) {
        s = s(x)
        assertNotNull(compareOne(s, "dependent S prefix"))
    }
    assertContentEquals(compareOne(scheme(13, 0)(sort(7)), "expected S result"),
                        compareOne(s.copy(raw = s.raw.expandSorts()), "saturated S under conversion"))
    assertNull(compareOne(s(zero), "S result rejects its argument"))
    val expansion = scheme(7, 0, 0)(zero)
    val short = scheme(13, 1)(scheme(6, 0, 0))
    assertFalse(compareOne(expansion, "eta-expanded")!!.contentEquals(compareOne(short, "eta-short")!!))
    val betaDomain = scheme(2, 0, 0)(zero)(expansion(scheme(5, 0, 0)))
    assertContentEquals(compareOne(id, "identity family"),
                        compareOne(scheme(13, 1)(betaDomain)(id), "convertible dependent domain"))

    // Both sides receive an independently constructed subject AND candidate type.
    // Include non-normal candidates as well as closed atoms.
    val subjects = allZero + listOf(id, id(sort(7)), product, s, short, expansion)
    val candidates = allZero + listOf(id(zero), product, betaDomain, short, expansion)
    val refSubjects = subjects.map { verifyPointfree(it.pointfree.inputStream()) }
    val refTypes = candidates.map { verifyPointfree(it.pointfree.inputStream()) }
    var valid = 0
    for ((i, subject) in subjects.withIndex()) for ((j, candidate) in candidates.withIndex()) {
        val expected = refSubjects[i] hasType refTypes[j]
        val input = subject.raw.bytes() + candidate.raw.bytes()
        assertEquals(expected, checkClaim(input.inputStream()), "claimed type $i/$j")
        val pair = hex.formatHex(subject.pointfree) + ":" + hex.formatHex(candidate.pointfree)
        emit("P", input, pair, if (expected) "1" else "0")
        if (expected) valid++
    }
    val pairs = subjects.size * candidates.size
    assertTrue(valid in 1..<pairs)
    assertTrue(successes > 700 && failures > 8_000)
    return "$successes accepted, $failures rejected, $claims type claims; " +
           "${partials.size} accepted rank-zero pairs extended with all 67 atoms; " +
           "$valid/$pairs independent subject/classifier pairs accepted"
}

internal class ComparisonTest {
    @Test fun pointfreeAndSubstitutionAgree() {
        println(compare())
    }
}

fun main() {
    val summary = compare { kind, raw, pointfree, result ->
        println(listOf(kind, hex.formatHex(raw), pointfree ?: "-", result)
                    .joinToString("\t"))
    }
    System.err.println(summary)
}
