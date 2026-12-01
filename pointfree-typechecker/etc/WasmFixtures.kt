package ptsrk.pointfree.typechecker

import java.io.ByteArrayOutputStream
import java.math.BigInteger
import java.util.Arrays
import kotlinx.collections.immutable.persistentListOf
import ptsrk.pointfree.typechecker.Part.*

// Compute the bytes expected by the Wasm tests from the Kotlin kernel.
fun checkBytes(input: ByteArray): ByteArray? =
    try { encode(verify(input.inputStream())) }
    catch (rejected: IllegalArgumentException) { null }

fun encode(j: Judgement): ByteArray = ByteArrayOutputStream().apply {
    emit(j.term.eval())
    emit(j.type.eval())
}.toByteArray()

private fun ByteArrayOutputStream.emit(n: NormalTerm) {
    when (n) {
        is NormalTerm.Sort -> {
            write(0)
            write(rankDigits(n.rank))
            write(0)
        }
        is NormalTerm.Head -> {
            repeat(n.arguments.size) { write(2) }
            write(1)
            require(n.index.value.bitLength() <= 32) { "Index exceeds the wire field" }
            val index = n.index.value.toLong()
            repeat(4) { write((index ushr (8 * it)).toInt()) }
            n.arguments.forEach(::emit)
        }
        is NormalTerm.Bind -> {
            write(if (n.kind == Binder.Lambda) 3 else 4)
            emit(n.domain)
            emit(n.body)
        }
    }
}

fun rankDigits(rank: Nat): ByteArray {
    var n = rank.value
    val base = BigInteger.valueOf(255)
    val digits = ArrayList<Byte>()
    while (n.signum() > 0) {
        val (q, r) = (n - BigInteger.ONE).divideAndRemainder(base)
        digits.add((r.toInt() + 1).toByte())
        n = q
    }
    return digits.asReversed().toByteArray()
}

private val partCodes = listOf(Ua, Ub, Uc, LastUniverse, A, B, ITerm, KTerm,
                               Bx, Cxy, STerm, SType, Family, Motive, Branch, Section)
private fun code(part: Part) = partCodes.indexOf(part).toByte()

fun domainBytes() = (listOf(0, 11, 18, 36).flatMap { catalogue[it].rule.domains } +
                     listOf(A, Bx)).map(::code).toByteArray()

fun rowBytes(): ByteArray = ByteArrayOutputStream().apply {
    for (row in catalogue) {
        write(row.fields.asInt)
        write(row.rule.domains.size)
        write(row.rule.lambdas.asInt)
        write(code(row.rule.tail).toInt())
    }
}.toByteArray()

fun pages(end: Long) = (end + 65535L) ushr 16
fun pastEnd(start: Long, length: Long): Long {
    require(length >= 0 && start >= 0 && start <= 0xffff_ffffL - length) { "Linear memory exhausted" }
    return start + length
}
fun compareBytes(a: ByteArray, b: ByteArray) =
    if (a.size == b.size) Arrays.compareUnsigned(a, b) else a.size.compareTo(b.size)
fun successor(a: Nat) = a + 1
fun productRank(a: Nat, b: Nat) = maxOf(successor(a), b)
fun equalAt(a: Term, b: Term, depth: Nat) = (a.eval(depth) == b.eval(depth))

fun checkIdentityEncoding() {
    val zero = Nat.ZERO
    val id = catalogue[11].instantiate(persistentListOf(zero))
    val answer = checkBytes(byteArrayOf(13, 0, 1, 0, 0, 1, 7, 0, 0)) ?: error("Expected a typed identity")
    check(answer.contentEquals(encode(id(u(zero))(u(Nat(7))))))
    check(answer.contentEquals(byteArrayOf(0, 7, 0, 0, 0)))
    check(checkBytes(byteArrayOf(13, 0, 1, 7, 0, 0, 1, 7, 0, 0)) == null)
}
