package ptsrk.mmzero.compiler

import java.io.DataInputStream
import java.io.DataOutputStream
import java.nio.BufferOverflowException
import kotlin.system.exitProcess

/** Transport from the existing normalized MMB reader to the extracted Rocq
 * datatype. Expand the public definitions in the actual table, including
 * occurrences under a parameterized abbreviation such as ti or ts. */
private class Trace(val p: BindingProgram, val out: DataOutputStream) {
    private var remaining = 262144
    private fun word(n: Int) {
        require(n >= 0)
        if (remaining-- == 0) throw BufferOverflowException()
        out.writeInt(n)
    }

    private data class Closure(val expr: BindingExpr, val env: List<Closure>?)
    private fun expr(e: BindingExpr, env: List<Closure>? = null) {
        val op = e.head - 256
        if (op < 0) {
            if (env == null) {
                word(9)
                word(e.head)
            } else {
                val actual = env[e.head]
                expr(actual.expr, actual.env)
            }
        } else if (op in 0..8) {
            word(op)
            e.children.forEach { expr(it, env) }
        } else {
            val body = requireNotNull(p.operators[op].body) { "expected a constructor or definition" }
            expr(body, e.children.map { Closure(it, env) })
        }
    }

    private fun atom(e: BindingExpr) {
        val op = e.head - 256
        // le,lt,max,lift,sub,red and stel,prefix,form,ax,h
        word(when (op) {
            in 19..24 -> op - 19
            in 31..35 -> op - 25
            else -> error("unknown judgment predicate")
        })
        word(e.children.size)
        e.children.forEach { expr(it) }
    }

    fun write() {
        require(p.sortCount == 4 && p.operators.size == 36)
        require(p.selected == p.judgments.lastIndex)
        word(p.selected)
        for (r in p.judgments.dropLast(1)) {
            require(r.kind == 2 && r.frame.dummies.isEmpty())
            word(r.frame.args.size)
            r.frame.args.forEach { require(!it.atom); word(it.sort) }
            word(r.hyps())
            r.formulas.forEach(::atom)
        }
        val thm = p.judgments.last()
        require(thm.kind == 6 && thm.frame.size() == 0 && thm.hyps() == 0)
        atom(thm.formulas.single())
        word(thm.proof.size)
        for (call in thm.proof) {
            word(call.callee)
            word(call.actuals.size)
            call.actuals.forEach { expr(it) }
            word(call.premises.size)
            call.premises.forEach(::word)
        }
        word(thm.root)
    }
}

private fun intake() {
    val input = DataInputStream(System.`in`)
    fun part(): ByteArray {
        val n = input.readInt()
        require(n in 1..1048576)
        return ByteArray(n).also { input.readFully(it) }
    }
    val spec = part()
    val name = part()
    val proof = part()
    require(input.read() == -1)
    val ordinal = readBindingName(spec, name)
    require(ordinal == 55) { "unexpected public theorem ordinal" }
    val words = readBindingCallsMmb(proof, ordinal)
    require(words.isNotEmpty()) { "unsupported stripped MMB trace" }
    System.out.write(words)
}

private fun trace() {
    val bytes = System.`in`.readNBytes(1048577)
    require(bytes.size <= 1048576 && bytes.size % 4 == 0)
    val p = BindingProgram(NbWords(bytes))
    p.declarations()
    p.callDeclarations()
    require(p.words.pos == p.words.end)
    DataOutputStream(System.out.buffered()).use { Trace(p, it).write() }
}

fun main(args: Array<String>) {
    try {
        when (args.toList()) {
            emptyList<String>() -> trace()
            listOf("--intake") -> intake()
            else -> error("unknown trace operation")
        }
    } catch (e: BufferOverflowException) {
        System.err.println("Hilbert reader exceeded the 1 MiB transport limit")
        exitProcess(2)
    } catch (e: StackOverflowError) {
        System.err.println("Hilbert reader exceeded the JVM stack")
        exitProcess(2)
    }
}
