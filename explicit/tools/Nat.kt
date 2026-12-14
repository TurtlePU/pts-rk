package ptsrk.explicit

import java.math.BigInteger

/** JVM representation of a Literate Kotlin natural. Values through Long.MAX_VALUE use Long. */
@JvmInline
value class Nat private constructor(private val magnitude: Number) : Comparable<Nat> {
    constructor(n: Long) : this(n as Number) { require(n >= 0) }
    constructor(n: Int) : this(n.toLong())

    companion object {
        val ZERO = Nat(0)
        private fun fromBig(n: BigInteger): Nat {
            require(n.signum() >= 0)
            return if (n.bitLength() <= 63) Nat(n.toLong()) else Nat(n as Number)
        }
    }

    private fun big(): BigInteger = magnitude as? BigInteger ?: BigInteger.valueOf(magnitude.toLong())
    override fun compareTo(other: Nat): Int {
        if (magnitude is Long && other.magnitude is Long) return magnitude.compareTo(other.magnitude)
        return big().compareTo(other.big())
    }
    operator fun compareTo(n: Int) = compareTo(n.toLong())
    operator fun compareTo(n: Long) = if (magnitude is Long) magnitude.compareTo(n) else 1
    operator fun plus(other: Nat): Nat {
        if (magnitude is Long && other.magnitude is Long) {
            val sum = magnitude + other.magnitude
            if (sum >= 0) return Nat(sum)
        }
        return fromBig(big() + other.big())
    }
    operator fun plus(n: Int) = this + Nat(n)
    operator fun minus(other: Nat): Nat {
        if (magnitude is Long && other.magnitude is Long) return Nat(magnitude - other.magnitude)
        return fromBig(big() - other.big())
    }
    operator fun minus(n: Int) = this - Nat(n)
    operator fun times(n: Int): Nat {
        require(n >= 0)
        if (n == 0) return ZERO
        if (magnitude is Long && magnitude <= Long.MAX_VALUE / n) return Nat(magnitude * n)
        return fromBig(big() * n.toBigInteger())
    }
    fun toLong(): Long {
        return if (magnitude is Long) magnitude else (magnitude as BigInteger).longValueExact()
    }
    override fun toString() = magnitude.toString()
}

fun Long.toNat() = Nat(this)

internal operator fun <T> List<T>.get(index: Nat): T = get(Math.toIntExact(index.toLong()))
internal operator fun Int.minus(n: Nat): Int = Math.toIntExact(Math.subtractExact(toLong(), n.toLong()))
