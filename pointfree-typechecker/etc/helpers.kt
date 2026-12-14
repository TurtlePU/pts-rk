package ptsrk.pointfree.typechecker

import java.math.BigInteger
import kotlinx.collections.immutable.ImmutableList as List

/** JVM representation of the predefined Literate Kotlin natural number. */
@JvmInline
value class Nat(val value: BigInteger) : Comparable<Nat> {
    constructor(n: Int) : this(n.toBigInteger())
    init { require(value.signum() >= 0) }
    companion object { val ZERO = Nat(0) }

    operator fun plus(n: Int) = Nat(value + n.toBigInteger())
    operator fun plus(n: Nat) = Nat(value + n.value)
    operator fun minus(n: Nat) = Nat(value - n.value)
    operator fun times(n: Int) = Nat(value * n.toBigInteger())
    operator fun compareTo(n: Int) = value.compareTo(n.toBigInteger())
    override fun compareTo(other: Nat) = value.compareTo(other.value)
    override fun toString() = value.toString()
}

operator fun Int.rangeUntil(end: Nat) = generateSequence(Nat(this)) { it + 1 }.takeWhile { it < end }
operator fun <T> List<T>.get(i: Nat): T = get(i.value.intValueExact())
fun <T> List<T>.getOrNull(i: Nat): T? = if (i < size) this[i] else null
fun <T> List<T>.subList(start: Int, end: Nat): List<T> = subList(start, end.value.intValueExact())
fun <T> List<T>.subList(start: Nat, end: Int): List<T> = subList(start.value.intValueExact(), end)

fun Long.toNat() = Nat(toBigInteger())
