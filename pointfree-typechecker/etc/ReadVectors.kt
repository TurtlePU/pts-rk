package ptsrk.pointfree.typechecker

import java.io.ByteArrayOutputStream
import java.io.File
import java.math.BigInteger
import java.util.HexFormat

private fun ByteArrayOutputStream.writeNat(value: Nat) {
    var n = value.value.longValueExact()
    if (n < 128) { write(n.toInt()); return }
    var length = 1
    var bits = 7
    while (length < 16 && n ushr bits > 0) { bits += length * 8 - 1; length *= 2 }
    val field = ByteArray(length)
    for (pos in length downTo 1) {
        val boundary = pos and (pos - 1) == 0
        val marker = if (boundary && pos < length) 128 else 0
        field[pos - 1] = ((n.toInt() and (if (boundary) 127 else 255)) or marker).toByte()
        n = n ushr (if (boundary) 7 else 8)
    }
    write(field)
}

private fun ByteArrayOutputStream.emit(term: NormalTerm) {
    when (term) {
        is NormalTerm.Sort -> { write(0); writeNat(term.rank) }
        is NormalTerm.Head -> {
            repeat(term.arguments.size) { write(2) }
            write(1)
            writeNat(term.index)
            term.arguments.forEach(::emit)
        }
        is NormalTerm.Bind -> {
            write(if (term.kind == Binder.Lambda) 3 else 4)
            emit(term.domain)
            emit(term.body)
        }
    }
}

private fun printRocqGoals(cases: File) {
    println("From PTSrk Require Import Syntax.")
    println("From PTSrk.Combinatory Require Import ProductCatalogue IdentityCatalogue ConstantCatalogue SubstitutionCatalogue.")
    println("Local Notation \"'𝒰' r\" := (Syntax.𝓤 r) (at level 1).")
    cases.forEachLine { row ->
        val (input, module, scheme) = row.split('\t')
        val judgement = verify(HexFormat.of().parseHex(input).inputStream()::read)
        println("Goal @${module}.subject 0 ($scheme) = ${judgement.term} /\\")
        println("     @${module}.declared_type 0 ($scheme) = ${judgement.type}.")
        println("Proof. split; reflexivity. Qed.")
    }
}

fun main(args: Array<String>) {
    if (args.size == 2 && args[0] == "--rocq") return printRocqGoals(File(args[1]))
    val hex = HexFormat.of()
    var total = 0
    File(args.single()).forEachLine { row ->
        val (input, expected) = row.split(':')
        val actual = try {
            val result = verify(hex.parseHex(input).inputStream()::read)
            hex.formatHex(ByteArrayOutputStream().apply {
                emit(result.term.eval())
                emit(result.type.eval())
            }.toByteArray())
        } catch (_: IllegalArgumentException) {
            "!"
        }
        check(actual == expected) { "Input ${input.take(120)}: expected $expected, got $actual" }
        total++
    }
    println("Kotlin agreed on $total certificates.")
}
