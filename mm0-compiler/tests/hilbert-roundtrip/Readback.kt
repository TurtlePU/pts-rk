package ptsrk.mmzero.compiler

import java.io.ByteArrayOutputStream
import java.io.File

// Called only after verification of the full MMB against the fixed reference
// theory and the single public ground theorem. No native input enters here.
private fun numeral(e: BindingExpr): Int = when (e.head - 256) {
    0 -> 0
    1 -> 1 + numeral(e.children.single())
    else -> error("expected a constructor numeral")
}

private fun writePilotNat(out: ByteArrayOutputStream, n: Int) {
    require(n in 0..255)
    if (n >= 128) out.write(128 or (n ushr 7))
    out.write(n and 127)
}

private fun native(out: ByteArrayOutputStream, e: BindingExpr, depth: Int) {
    val op = e.head - 256
    when (op) {
        2 -> {
            out.write(0)
            val n = numeral(e.children.single())
            writePilotNat(out, n)
        }
        3 -> {
            val i = numeral(e.children.single())
            require(i < depth)
            out.write(1)
            writePilotNat(out, i)
        }
        4, 5, 6 -> {
            val tag = when (op) { 4 -> 2; 5 -> 4; else -> 3 }
            out.write(tag)
            native(out, e.children[0], depth)
            native(out, e.children[1], if (tag == 2) depth else depth + 1)
        }
        else -> error("nonliteral term in round-trip pilot")
    }
}

fun main(args: Array<String>) {
    val spec = File(args[0]).readBytes()
    val ordinal = readBindingName(spec, "probe".toByteArray(), false)
    require(ordinal == 55)
    val normalized = readBindingCallsMmb(File(args[1]).readBytes(), ordinal)
    require(normalized.contentEquals(File(args[2]).readBytes()))
    val program = BindingProgram(NbWords(normalized))
    program.declarations()
    program.callDeclarations()
    require(program.words.pos == program.words.end && program.operators.size == 36)
    require(program.selected == 55 && program.judgments.size == 56)
    val selected = program.judgments[program.selected]
    val conclusion = selected.formulas.single()
    require(selected.frame.args.isEmpty() && conclusion.head == 256 + 35) // h
    require(conclusion.children.size == 2)
    val source = spec.toString(Charsets.US_ASCII)
    fun names(pattern: String) = Regex(pattern, RegexOption.MULTILINE)
        .findAll(source).map { it.groupValues[1] }.toList()
    val operators = names("^(?:term|def) (\\w+)")
    val axioms = names("^axiom (\\w+)")
    fun show(e: BindingExpr): String {
        val name = operators[e.head - 256]
        return if (e.children.isEmpty()) name
               else e.children.joinToString(" ", "($name ", ")", transform = ::show)
    }
    File(args[3]).bufferedWriter().use { log ->
        log.appendLine("node\trule ID\trule\tactuals\tpremise nodes")
        selected.proof.forEachIndexed { index, node ->
            log.appendLine(listOf(index, node.callee, axioms[node.callee],
                node.actuals.joinToString(" ", transform = ::show),
                node.premises.joinToString(" ")).joinToString("\t"))
        }
        log.appendLine("root\t${selected.root}")
    }
    val out = ByteArrayOutputStream()
    conclusion.children.forEach { native(out, it, 0) }
    System.out.write(out.toByteArray())
}
