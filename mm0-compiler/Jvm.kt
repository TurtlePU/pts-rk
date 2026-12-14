package ptsrk.mmzero.compiler

import java.io.DataInputStream
import java.nio.BufferOverflowException
import kotlin.system.exitProcess

private fun limit(message: String): Nothing {
    System.err.println(message)
    exitProcess(2)
}

// Process transport only. The three front-end inputs are immutable snapshots.
fun main(args: Array<String>) {
    val profile = args.singleOrNull() ?: "projection"
    require(args.size <= 1 && profile in listOf("projection", "nonbinding", "binding", "binding-calls", "binding-concrete", "explicit-public"))
    val nonbinding = profile == "nonbinding"
    val input = DataInputStream(System.`in`.buffered())
    fun bytes(): ByteArray {
        val length = input.readInt()
        require(length in 1..1048576)
        return ByteArray(length).also(input::readFully)
    }
    val spec = bytes()
    val name = bytes()
    if (profile == "explicit-public") {
        require(input.read() == -1)
        val signature = readNonbindingSignature(spec, name)
        require(signature.isNotEmpty()) { "Invalid public signature or missing theorem" }
        System.out.write(signature)
        return
    }
    val proof = bytes()
    require(input.read() == -1)
    if (profile.startsWith("binding")) {
        val calls = profile != "binding"
        val concrete = profile == "binding-concrete"
        val ordinal = readBindingName(spec, name, concrete)
        require(ordinal >= 0) { "Invalid public signature or missing theorem" }
        val normalized = try {
            when {
                concrete -> readBindingConcreteMmb(proof, ordinal)
                calls -> readBindingCallsMmb(proof, ordinal)
                else -> readBindingMmb(proof, ordinal)
            }
        } catch (_: BufferOverflowException) {
            limit("MM0 proof exceeds the 1 MiB normalized stream limit")
        }
        require(normalized.isNotEmpty()) { "Invalid proof stream for the binding profile" }
        val pair = try { linkBinding(normalized, calls) }
        catch (_: BufferOverflowException) { limit("PTS-rk certificate exceeds the 1 MiB output limit") }
        require(pair.isNotEmpty()) { "Could not elaborate the dependency telescope" }
        System.out.write(pair)
        return
    }
    val signature = if (nonbinding) readNonbindingSignature(spec, name) else readSignature(spec, name)
    require(signature.isNotEmpty()) { "Invalid public signature or missing theorem" }
    val rows = if (nonbinding) readNonbindingMmb(proof) else readMmb(proof)
    require(rows.isNotEmpty()) { "Invalid proof stream for the selected profile" }
    val pair = if (nonbinding) linkNonbinding(signature, rows) else linkProjection(signature, rows)
    require(pair.isNotEmpty()) { "Public statement and proof disagree" }
    System.out.write(pair)
}
